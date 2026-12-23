/-
Tests for the notions of `Canon.TensorCat.PivotalCover`.
-/
import Canon.TensorCat.PivotalCover
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.SphericalCover.Fusion
import Canon.Lemmas.SphericalCover.OfIso
import Canon.Lemmas.TensorCat.Equivalence.GlobalDim
import Canon.Lemmas.TensorCat.FourthDual
import Canon.Lemmas.TensorCat.FourthDualExistence
import Canon.Lemmas.TensorCat.FourthDualRotation
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecSpherical

/-!
# Tests for the pivotal cover of a fusion category

The canonical isomorphism with the fourth dual exists and is unique in a fusion category over
an algebraically closed field, is characterised at simple objects by the squared norm as in
Theorem 7.21.7 of Etingof, Gelaki, Nikshych and Ostrik, is `(j_X)ᘁᘁ ∘ j_X` in a spherical category,
and turns the loop of their Corollary 7.21.8 into the quantum trace. Every
object lifts to the pivotal cover; over a simple object the cover has exactly the two objects
`(V, ψ)` and `(V, -ψ)`, not isomorphic and of opposite dimensions. The composition, the tensor
products of morphisms, the associators and the unitors of the cover are those of the
underlying objects, the isomorphism of a tensor product is the tensor product of the
isomorphisms, the dual of `(V, ψ)` is `(Vᘁ, (ψᘁ)⁻¹)` with the pairings of `V`, and the pivotal
structure is `ψ`. The dimension of `(V, ψ)`, read in the underlying category, is the quantum
trace of the dual of `ψ⁻¹`, and that of its dual is the quantum trace of `ψ`; the cover of a
fusion category is spherical, its unit object has dimension `1`, and for vector spaces the
dimensions are plus and minus the dimensions of the spaces.

What holds for the cover formed with any family `g` of isomorphisms with the properties of the
canonical one, in any monoidal category with duals, is stated for `PivotalCover.Obj g`. The
pointed category of a bicharacter has such a family and is not a fusion category; it gives
explicit values there. In a fusion category over an algebraically closed field every such
family is the canonical isomorphism, and `PivotalCover.Obj g` is the pivotal cover.
-/

namespace TensorCat.PivotalCoverSanity

open CategoryTheory MonoidalCategory

universe w v u

section Generic

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-! ### The canonical isomorphism with the fourth dual -/

/-- Property. A fusion category over an algebraically closed field has at most one canonical
isomorphism with the fourth dual. -/
theorem canonicalFourthDual_subsingleton : Subsingleton (canonicalFourthDual.FamilyOver k C) := by
  refine ⟨fun g g' => Subtype.ext (funext fun X => ?_)⟩
  exact Iso.ext (hom_eq_of_natural_of_simple k g.naturality g.simple g'.naturality g'.simple X)

include k in
/-- Property. Every isomorphism with the properties of a canonical isomorphism is the canonical
isomorphism of the category: the choice in its definition is a choice among one. -/
theorem eq_canonicalFourthDual (g : canonicalFourthDual.Family C) :
    g = canonicalFourthDual.family k C :=
  (canonicalFourthDual_subsingleton k).elim g (canonicalFourthDual.family k C)

/-- Property. Every family of isomorphisms with the properties of a canonical isomorphism has
the components of the canonical isomorphism of the category. -/
theorem iso_eq_canonicalFourthDual (g : canonicalFourthDual.Family C) (X : C) :
    g.iso X = canonicalFourthDual k C X := by
  rw [eq_canonicalFourthDual k g]
  rfl

/-- Property. The canonical isomorphism of the category is natural. -/
theorem canonicalFourthDual_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (canonicalFourthDual k C Y).hom = (canonicalFourthDual k C X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ :=
  (canonicalFourthDual.family k C).naturality f

/-- Property. The canonical isomorphism of the category is compatible with the tensor product,
through the comparison of the fourth duals of a tensor product. -/
theorem canonicalFourthDual_tensor (X Y : C) :
    (canonicalFourthDual k C (X ⊗ Y)).hom ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
        doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) =
      (canonicalFourthDual k C X).hom ⊗ₘ (canonicalFourthDual k C Y).hom :=
  (canonicalFourthDual.family k C).tensor X Y

/-- Value. On a simple object `X` the canonical isomorphism of the category is `aᘁᘁ ∘ a` for
every isomorphism `a : X ≅ Xᘁᘁ` whose quantum trace equals that of the dual of its inverse. -/
theorem canonicalFourthDual_hom_of_simple (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C))
    (h : quantumTraceB a.hom = quantumTraceB (a.invᘁ)) :
    (canonicalFourthDual k C X).hom = a.hom ≫ (a.homᘁ)ᘁ :=
  (canonicalFourthDual.family k C).simple X a h

/-- Value. On a simple object the canonical isomorphism is `aᘁᘁ ∘ a` for some isomorphism `a`
with the double dual whose quantum trace equals that of the dual of its inverse. -/
theorem exists_iso_hom_eq_of_simple (g : canonicalFourthDual.FamilyOver k C) (X : C) [Simple X] :
    ∃ a : X ≅ ((Xᘁ : C)ᘁ : C), quantumTraceB a.hom = quantumTraceB (a.invᘁ) ∧
      (g.iso X).hom = a.hom ≫ (a.homᘁ)ᘁ := by
  obtain ⟨a, ha⟩ := exists_iso_quantumTrace_eq k X
  exact ⟨a, ha, g.simple X a ha⟩

/-- Value. On a simple object `X` the canonical isomorphism is the isomorphism `a : X ≅ Xᘁᘁ` of
quantum trace `1` followed by the inverse of the dual of the isomorphism `b : Xᘁ ≅ Xᘁᘁᘁ` of quantum
trace `1`. -/
theorem canonicalFourthDual_hom_eq_comp (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C))
    (b : (Xᘁ : C) ≅ (((Xᘁ : C)ᘁ : C)ᘁ : C)) (ha : quantumTraceB a.hom = 𝟙 (𝟙_ C))
    (hb : quantumTraceB b.hom = 𝟙 (𝟙_ C)) :
    (canonicalFourthDual k C X).hom = a.hom ≫ b.invᘁ := by
  obtain ⟨c, hc⟩ := exists_iso_quantumTrace_eq k X
  rw [comp_mate_inv_eq_comp_doubleMate k a b ha hb c hc]
  exact (canonicalFourthDual.family k C).simple X c hc

/-- Value. For every isomorphism `a : X ≅ Xᘁᘁ` of a simple object `X`, the quantum traces of `a` and
of `a⁻¹ : Xᘁᘁ ⟶ X` followed by the canonical isomorphism multiply to the squared norm `|X|²`. -/
theorem quantumTrace_mul_quantumTrace_canonicalFourthDual (X : C) [Simple X]
    (a : X ≅ ((Xᘁ : C)ᘁ : C)) :
    endScalar k (quantumTraceB a.hom) *
        endScalar k (quantumTraceB (a.inv ≫ (canonicalFourthDual k C X).hom)) =
      squaredNorm k X := by
  rw [squaredNorm_eq_squaredNormOf k X a, squaredNormOf, ← quantumTrace_mate_eq_loop,
    quantumTrace_comp]
  exact congrArg (_ * endScalar k ·) (quantumTrace_eq_quantumTrace_comp_mate k
    (canonicalFourthDual.family k C).naturality (canonicalFourthDual.family k C).simple
    (rightAdjointMate a.inv)).symm

/-- Property (Etingof, Gelaki, Nikshych, Ostrik, Theorem 7.21.7). At a simple object `X` the
canonical isomorphism is characterised by the squared norm: it is the only `e : X ≅ Xᘁᘁᘁᘁ` for which
the quantum traces of `a` and of `a⁻¹` followed by `e` multiply to `|X|²`, for every isomorphism
`a : X ≅ Xᘁᘁ`. -/
theorem eq_canonicalFourthDual_iff (X : C) [Simple X] (e : X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)) :
    e = canonicalFourthDual k C X ↔ ∀ a : X ≅ ((Xᘁ : C)ᘁ : C),
      endScalar k (quantumTraceB a.hom) * endScalar k (quantumTraceB (a.inv ≫ e.hom)) =
        squaredNorm k X := by
  refine ⟨fun h => h ▸ quantumTrace_mul_quantumTrace_canonicalFourthDual k X, fun h => ?_⟩
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨a⟩ := nonempty_iso_rightDual_rightDual k X
  obtain ⟨s, hs⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X)
    (e.hom ≫ (canonicalFourthDual k C X).inv)
  have he : e.hom = s • (canonicalFourthDual k C X).hom := by
    rw [← Category.comp_id e.hom, ← (canonicalFourthDual k C X).inv_hom_id, ← Category.assoc, ← hs,
      Linear.smul_comp, Category.id_comp]
  have h0 : squaredNorm k X ≠ 0 := by
    rw [squaredNorm_eq_squaredNormOf k X a, squaredNormOf, ← quantumTrace_mate_eq_loop]
    exact endScalar_quantumTrace_mul_ne_zero k a
  have h1 := h a
  rw [he, Linear.comp_smul, quantumTrace_const_smul,
    endScalar_smul (IsTensor.unit_end (k := k) (C := C)), mul_left_comm,
    quantumTrace_mul_quantumTrace_canonicalFourthDual] at h1
  have h2 : s = 1 := mul_right_cancel₀ h0 (by rw [h1, one_mul])
  exact Iso.ext (by rw [he, h2, one_smul])

/-- Value. On a simple object `X` the canonical isomorphism is `|X|²` times `aᘁᘁ ∘ a` for the
isomorphism `a : X ≅ Xᘁᘁ` of quantum trace `1`. -/
theorem canonicalFourthDual_hom_eq_squaredNorm_smul (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C))
    (ha : quantumTraceB a.hom = 𝟙 (𝟙_ C)) :
    (canonicalFourthDual k C X).hom = squaredNorm k X • (a.hom ≫ (a.homᘁ)ᘁ) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit := IsTensor.unit_end (k := k) (C := C)
  have hn : squaredNorm k X = endScalar k (quantumTraceB (a.invᘁ)) := by
    rw [squaredNorm_eq_squaredNormOf k X a, squaredNormOf, ← quantumTrace_mate_eq_loop]
    exact (congrArg (endScalar k · * _) ha).trans
      (by rw [endScalar_id k (id_ne_zero_of_bijective_algebraMap hunit), one_mul])
  have h0 : squaredNorm k X ≠ 0 := by
    rw [hn]
    exact right_ne_zero_of_mul (endScalar_quantumTrace_mul_ne_zero k a)
  rw [canonicalFourthDual_hom_eq_comp k X a
    ⟨(squaredNorm k X)⁻¹ • a.invᘁ, squaredNorm k X • a.homᘁ, by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ h0, one_smul,
        ← comp_rightAdjointMate, a.hom_inv_id, rightAdjointMate_id], by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ h0, one_smul,
        ← comp_rightAdjointMate, a.inv_hom_id, rightAdjointMate_id]⟩ ha (by
      rw [quantumTrace_const_smul, ← endScalar_smul_id_eq hunit (quantumTraceB (a.invᘁ)), ← hn,
        smul_smul, inv_mul_cancel₀ h0, one_smul]),
    rightAdjointMate_smul, Linear.comp_smul]

/-- Property. The canonical isomorphism at a dual object is the inverse of the dual of the
canonical isomorphism. -/
theorem iso_rightDual_hom_comp (g : canonicalFourthDual.FamilyOver k C) (X : C) :
    (g.iso (Xᘁ : C)).hom ≫ ((g.iso X).hom)ᘁ = 𝟙 (Xᘁ : C) :=
  comp_rightAdjointMate_eq_id k g.naturality g.simple X

/-- Property (Etingof, Gelaki, Nikshych, Ostrik, Corollary 7.21.8). For every morphism
`f : V ⟶ Vᘁᘁ` the quantum trace of `f` is the loop
`𝟙 ⟶ Vᘁ ⊗ Vᘁᘁ ⟶ Vᘁ ⊗ V ⟶ 𝟙` of `fᘁᘁ` followed by the inverse of the canonical isomorphism. -/
theorem coevaluation_whiskerLeft_inv_evaluation (g : canonicalFourthDual.FamilyOver k C) (V : C)
    (f : V ⟶ ((Vᘁ : C)ᘁ : C)) :
    η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ ((fᘁ)ᘁ ≫ (g.iso V).inv) ≫ ε_ V (Vᘁ : C) =
      quantumTraceB f :=
  loop_eq_quantumTrace k g.naturality g.simple V f

include k in
/-- Non-example. A multiple `c • g` of the canonical isomorphism by a scalar `c ≠ 1` is not
the family of components of a canonical isomorphism. -/
theorem not_exists_iso_hom_eq_smul (g : canonicalFourthDual.Family C) (c : k) (hc : c ≠ 1) :
    ¬ ∃ g' : canonicalFourthDual.Family C, ∀ X : C, (g'.iso X).hom = c • (g.iso X).hom := by
  rintro ⟨g', h⟩
  have h1 := h (𝟙_ C)
  rw [(canonicalFourthDual_subsingleton k).elim g' g] at h1
  have hunit := IsTensor.unit_end (k := k) (C := C)
  have h2 : (1 : k) • 𝟙 (𝟙_ C) = c • 𝟙 (𝟙_ C) := by
    rw [one_smul, ← (g.iso (𝟙_ C)).hom_inv_id, ← Linear.smul_comp, ← h1]
  exact hc (smul_id_injective k (id_ne_zero_of_bijective_algebraMap hunit) h2).symm

/-! ### Spherical categories -/

section Spherical

variable [PivotalCategoryB C] [IsSpherical C]

open PivotalCategoryB

/-- The isomorphism `(j_X)ᘁᘁ ∘ j_X : X ≅ Xᘁᘁᘁᘁ` of a pivotal category with pivotal isomorphisms
`j_X : X ≅ Xᘁᘁ`. -/
@[reducible] def pivotalSquare (X : C) : X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C) where
  hom := (pivotalIso X).hom ≫ ((pivotalIso X).homᘁ)ᘁ
  inv := ((pivotalIso X).invᘁ)ᘁ ≫ (pivotalIso X).inv
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (((pivotalIso X).homᘁ)ᘁ), ← comp_rightAdjointMate,
      ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id, rightAdjointMate_id,
      Category.id_comp, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (pivotalIso X).inv, Iso.inv_hom_id,
      Category.id_comp, ← comp_rightAdjointMate, ← comp_rightAdjointMate, Iso.inv_hom_id,
      rightAdjointMate_id, rightAdjointMate_id]

omit [Preadditive C] [IsSpherical C] in
theorem pivotalSquare_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (pivotalSquare Y).hom = (pivotalSquare X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ := by
  rw [← Category.assoc, pivotalIso_naturality, Category.assoc, Category.assoc,
    ← comp_rightAdjointMate, ← comp_rightAdjointMate, pivotalIso_naturality,
    comp_rightAdjointMate, comp_rightAdjointMate]

include k in
theorem pivotalSquare_hom_of_simple (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C))
    (ha : quantumTraceB a.hom = quantumTraceB (a.invᘁ)) :
    (pivotalSquare X).hom = a.hom ≫ (a.homᘁ)ᘁ :=
  comp_rightAdjointMate_eq_of_quantumTrace_eq k a (pivotalIso X) ha (by
    rw [quantumTrace_mate_eq_loop]
    have h := IsSpherical.leftTrace_eq_rightTrace (𝟙 X)
    unfold leftTrace rightTrace at h
    rw [Category.comp_id, Category.id_comp] at h
    exact h.symm)

/-- Example. In a spherical fusion category over an algebraically closed field, with pivotal
isomorphisms `j_X : X ≅ Xᘁᘁ`, the isomorphisms `(j_X)ᘁᘁ ∘ j_X` form the canonical isomorphism
with the fourth dual. -/
@[reducible] def ofSpherical : canonicalFourthDual.Family C :=
  ⟨pivotalSquare, pivotalSquare_naturality,
    fun X Y => by
      rw [Category.assoc, ← Category.assoc (((pivotalIso (X ⊗ Y)).homᘁ)ᘁ),
        ← comp_rightAdjointMate, ← comp_rightAdjointMate, pivotalIso_tensor,
        doubleDualTensorHom_naturality, ← Category.assoc, pivotalIso_tensor,
        MonoidalCategory.tensorHom_comp_tensorHom],
    (exists_natural_iso_quantumTrace_eq_one k).imp fun _ ht => ⟨ht.1, ht.2, fun X =>
      hom_eq_comp_mate_inv k pivotalSquare_naturality (pivotalSquare_hom_of_simple k) ht.1 ht.2 X⟩⟩

include k in
/-- Value. In a spherical fusion category every canonical isomorphism with the fourth dual has
the components `(j_X)ᘁᘁ ∘ j_X`. -/
theorem iso_hom_eq_of_spherical (g : canonicalFourthDual.Family C) (X : C) :
    (g.iso X).hom = (pivotalIso X).hom ≫ ((pivotalIso X).homᘁ)ᘁ := by
  rw [(canonicalFourthDual_subsingleton k).elim g (ofSpherical k)]

/-- Value. In a spherical fusion category over an algebraically closed field the canonical
isomorphism with the fourth dual has the components `(j_X)ᘁᘁ ∘ j_X`. -/
theorem canonicalFourthDual_iso_hom_of_spherical (X : C) :
    (canonicalFourthDual k C X).hom = (pivotalIso X).hom ≫ ((pivotalIso X).homᘁ)ᘁ :=
  iso_hom_eq_of_spherical k (canonicalFourthDual.family k C) X

/-- Example. In a spherical fusion category the pair `(V, j_V)` of an object and its pivotal
isomorphism is an object of the pivotal cover, and its dimension in the cover, read in `C`, is
the dimension of `V`. -/
theorem exists_pivotalCover_of_spherical (V : C) :
    ∃ Y : (PivotalCover k C).1, Y.obj = V ∧ (PivotalCategoryB.dim Y).1 = PivotalCategoryB.dim V :=
  ⟨PivotalCover.Obj.mk V (pivotalIso V) (canonicalFourthDual_iso_hom_of_spherical k V).symm,
    rfl, rfl⟩

end Spherical

/-! ### The pivotal cover -/

section Cover

variable {g : canonicalFourthDual.Family C}

/-- Example. Over every simple object lies an object of the pivotal cover. -/
theorem exists_obj_eq_of_simple (X : C) [Simple X] : ∃ Y : (PivotalCover k C).1, Y.obj = X := by
  obtain ⟨a, ha⟩ := exists_iso_quantumTrace_eq k X
  exact ⟨PivotalCover.Obj.mk X a ((canonicalFourthDual.family k C).simple X a ha).symm, rfl⟩

include k in
/-- Example. Every fusion category over an algebraically closed field has a canonical
isomorphism with the fourth dual. -/
theorem nonempty_canonicalFourthDual : Nonempty (canonicalFourthDual.Family C) :=
  ⟨canonicalFourthDual.family k C⟩

/-- Property. In a fusion category over an algebraically closed field the cover formed with any
family of isomorphisms that has the properties of the canonical isomorphism is the pivotal
cover. -/
theorem obj_eq_pivotalCover (g : canonicalFourthDual.Family C) :
    PivotalCover.Obj g = (PivotalCover k C).1 := by
  rw [eq_canonicalFourthDual k g]

/-- Example. Every object of a fusion category over an algebraically closed field is the
underlying object of an object of the pivotal cover. -/
theorem exists_obj_eq (V : C) : ∃ Y : (PivotalCover k C).1, Y.obj = V := by
  obtain ⟨ψ, hψ⟩ := exists_iso_comp_doubleMate_eq k (canonicalFourthDual.family k C).naturality
    (canonicalFourthDual.family k C).simple V
  exact ⟨PivotalCover.Obj.mk V ψ hψ, rfl⟩

/-- Property. An isomorphism `ψ : V ≅ Vᘁᘁ` satisfies the equation of the pivotal cover exactly
when the quantum traces of `f ≫ ψ` and of the dual of `ψ⁻¹ ≫ f` agree for every endomorphism
`f` of `V`. -/
theorem comp_eq_iff (g : canonicalFourthDual.FamilyOver k C) {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) :
    ψ.hom ≫ (ψ.homᘁ)ᘁ = (g.iso V).hom ↔
      ∀ f : V ⟶ V, quantumTraceB (f ≫ ψ.hom) = quantumTraceB ((ψ.inv ≫ f)ᘁ) :=
  (isBalancedIso_iff_comp_doubleMate_eq k g.naturality g.simple ψ).symm

/-- Example. With `(V, ψ)` the pair `(V, -ψ)` is an object of the pivotal cover. -/
@[reducible] noncomputable def neg (Y : (PivotalCover k C).1) : (PivotalCover k C).1 :=
  PivotalCover.Obj.mk Y.obj
    { hom := -Y.iso.hom
      inv := -Y.iso.inv
      hom_inv_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Iso.hom_inv_id]
      inv_hom_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Iso.inv_hom_id] }
    (by
      have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
      have := IsMultitensor.monoidalLinear (k := k) (C := C)
      have hY : Y.iso.hom ≫ (Y.iso.homᘁ)ᘁ = (canonicalFourthDual k C Y.obj).hom := Y.comp_eq
      change (-Y.iso.hom) ≫ ((-Y.iso.hom)ᘁ)ᘁ = (canonicalFourthDual k C Y.obj).hom
      rw [← neg_one_smul k Y.iso.hom, rightAdjointMate_smul, rightAdjointMate_smul,
        Linear.smul_comp, Linear.comp_smul, smul_smul, neg_one_mul, neg_neg, one_smul, hY])

/-- Property. Over a simple object there are at most two objects of the pivotal cover: two
isomorphisms `ψ` with `ψᘁᘁ ∘ ψ = g` differ at most by a sign. -/
theorem eq_or_eq_neg_of_simple (Y : (PivotalCover k C).1) [Simple Y.obj]
    (ψ : Y.obj ≅ ((Y.objᘁ : C)ᘁ : C))
    (hψ : ψ.hom ≫ (ψ.homᘁ)ᘁ = (canonicalFourthDual k C Y.obj).hom) :
    ψ.hom = Y.iso.hom ∨ ψ.hom = -Y.iso.hom :=
  eq_or_eq_neg_of_comp_eq k Y.iso ψ Y.comp_eq hψ

/-- Property. In characteristic different from `2` the two objects `(V, ψ)` and `(V, -ψ)` over
a simple object `V` are different. -/
theorem iso_hom_ne_neg (h2 : (2 : k) ≠ 0) (Y : (PivotalCover k C).1) [Simple Y.obj] :
    Y.iso.hom ≠ -Y.iso.hom := by
  intro h
  have h1 : (2 : k) • Y.iso.hom = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    rw [add_neg_cancel]
  have h3 : Y.iso.hom = 0 := (smul_eq_zero.mp h1).resolve_left h2
  exact id_nonzero Y.obj (by rw [← Y.iso.hom_inv_id, h3, Limits.zero_comp])

/-- Value. In characteristic `2`, outside the setting of the sources, a simple object `V` has
exactly one lift to the pivotal cover, not two: every isomorphism `ψ` with `ψᘁᘁ ∘ ψ = g_V` is
the isomorphism of the given object over `V`. -/
theorem eq_of_simple_of_two_eq_zero (h2 : (2 : k) = 0) (Y : (PivotalCover k C).1) [Simple Y.obj]
    (ψ : Y.obj ≅ ((Y.objᘁ : C)ᘁ : C))
    (hψ : ψ.hom ≫ (ψ.homᘁ)ᘁ = (canonicalFourthDual k C Y.obj).hom) :
    ψ.hom = Y.iso.hom := by
  rcases eq_or_eq_neg_of_simple k Y ψ hψ with h | h
  · exact h
  · rw [h, neg_eq_iff_add_eq_zero, ← two_smul k Y.iso.hom, h2, zero_smul]

/-- Property. In characteristic different from `2` there is no nonzero morphism of the pivotal
cover from `(V, ψ)` to `(V, -ψ)` when `V` is simple; so these are two non-isomorphic objects
over `V`. -/
theorem hom_neg_eq_zero (h2 : (2 : k) ≠ 0) (Y : (PivotalCover k C).1) [Simple Y.obj]
    (f : Y ⟶ neg k Y) : f.1 = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨f, hf⟩ := f
  change f ≫ (-Y.iso.hom) = Y.iso.hom ≫ (fᘁ)ᘁ at hf
  change f = 0
  obtain ⟨c, rfl⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k Y.obj) f
  rw [rightAdjointMate_smul, rightAdjointMate_smul, rightAdjointMate_id, rightAdjointMate_id,
    Linear.comp_smul, Category.comp_id, Preadditive.comp_neg, Linear.smul_comp,
    Category.id_comp] at hf
  have h1 : (2 * c) • Y.iso.hom = 0 := by
    rw [mul_smul, two_smul]
    nth_rewrite 1 [← hf]
    rw [neg_add_cancel]
  have h3 : c = 0 := by
    rcases smul_eq_zero.mp h1 with h | h
    · exact (mul_eq_zero.mp h).resolve_left h2
    · exact absurd (by rw [← Y.iso.hom_inv_id, h, Limits.zero_comp]) (id_nonzero Y.obj)
  rw [h3, zero_smul]

/-- Non-example. A multiple `c • ψ` of the isomorphism of an object `(V, ψ)` of the pivotal
cover, with `V` not zero and `c ^ 2 ≠ 1`, does not give an object of the pivotal cover. -/
theorem smul_comp_ne (Y : (PivotalCover k C).1) (hY : 𝟙 Y.obj ≠ 0) (c : k) (hc : c * c ≠ 1)
    (ψ : Y.obj ≅ ((Y.objᘁ : C)ᘁ : C)) (hψ : ψ.hom = c • Y.iso.hom) :
    ψ.hom ≫ (ψ.homᘁ)ᘁ ≠ (canonicalFourthDual k C Y.obj).hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  intro h
  have hY' : Y.iso.hom ≫ (Y.iso.homᘁ)ᘁ = (canonicalFourthDual k C Y.obj).hom := Y.comp_eq
  rw [hψ, rightAdjointMate_smul, rightAdjointMate_smul, Linear.smul_comp, Linear.comp_smul,
    smul_smul, hY'] at h
  have h2 : (c * c) • 𝟙 Y.obj = (1 : k) • 𝟙 Y.obj := by
    rw [one_smul, ← (canonicalFourthDual k C Y.obj).hom_inv_id, ← Linear.smul_comp, h]
  exact hc (smul_id_injective k hY h2)

/-! ### Duals and dimensions -/

omit [Linear k C] [IsFusion k C] in
/-- Value. The dual of `(V, ψ)` in the pivotal cover is `(Vᘁ, (ψᘁ)⁻¹)`, with the coevaluation
and the evaluation of `V`, and its double dual is `(Vᘁᘁ, ψᘁᘁ)`. -/
theorem rightDual_obj_iso (Y : PivotalCover.Obj g) :
    (Yᘁ).obj = (Y.objᘁ : C) ∧ (Yᘁ).iso.hom = Y.iso.invᘁ ∧ (Yᘁ).iso.inv = Y.iso.homᘁ ∧
      (η_ Y Yᘁ).1 = η_ Y.obj (Y.objᘁ : C) ∧ (ε_ Y Yᘁ).1 = ε_ Y.obj (Y.objᘁ : C) ∧
      ((Yᘁ)ᘁ).iso.hom = (Y.iso.homᘁ)ᘁ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Value. The canonical pivotal structure of the pivotal cover, its last component, is `ψ` at
`(V, ψ)`, an isomorphism of the cover from `(V, ψ)` to its double dual. -/
theorem pivotalIso_val (Y : (PivotalCover k C).1) :
    ((PivotalCover k C).2.2.2.2.2.2.pivotalIso Y).hom.1 = Y.iso.hom ∧
      ((PivotalCover k C).2.2.2.2.2.2.pivotalIso Y).inv.1 = Y.iso.inv :=
  ⟨PivotalCover.Obj.pivotalIso_hom_val Y, rfl⟩

omit [Linear k C] [IsFusion k C] in
/-- Value. The dimension of `(V, ψ)` for the canonical pivotal structure of the cover, read in
`C`, is the quantum trace of the dual of `ψ⁻¹`. -/
theorem dim_val (Y : PivotalCover.Obj g) :
    (PivotalCategoryB.dim Y).1 = quantumTraceB (Y.iso.invᘁ) := by
  rw [quantumTrace_mate_eq_loop]
  change η_ (Y.objᘁ : C) ((Y.objᘁ : C)ᘁ : C) ≫ (Y.objᘁ : C) ◁ (Y.iso.inv ≫ 𝟙 Y.obj) ≫
    ε_ Y.obj (Y.objᘁ : C) = _
  rw [Category.comp_id]

omit [Linear k C] [IsFusion k C] in
/-- Value. The dimension of the dual of `(V, ψ)`, read in `C`, is the quantum trace of `ψ`,
and so is the right trace of the identity of `(V, ψ)`. -/
theorem dim_rightDual_val (Y : PivotalCover.Obj g) :
    (PivotalCategoryB.dim Yᘁ).1 = quantumTraceB Y.iso.hom ∧
      (PivotalCategoryB.rightTrace (𝟙 Y)).1 = quantumTraceB Y.iso.hom := by
  refine ⟨?_, ?_⟩
  · rw [dim_val, ← quantumTrace_rightAdjointMate_rightAdjointMate Y.iso.hom]
    rfl
  · refine (congrArg (fun a : Y.obj ⟶ ((Y.objᘁ : C)ᘁ : C) =>
      η_ Y.obj (Y.objᘁ : C) ≫ (𝟙 Y.obj ≫ a) ▷ (Y.objᘁ : C) ≫
        ε_ (Y.objᘁ : C) ((Y.objᘁ : C)ᘁ : C)) (PivotalCover.Obj.pivotalIso_hom_val Y)).trans ?_
    rw [Category.id_comp]
    rfl

include k in
/-- Property (sphericity). An object of the pivotal cover and its dual have the same
dimension. -/
theorem dim_rightDual (Y : PivotalCover.Obj g) : PivotalCategoryB.dim Yᘁ = PivotalCategoryB.dim Y :=
  Subtype.ext (by
    rw [(dim_rightDual_val Y).1, dim_val]
    exact (quantumTrace_mate_inv_eq_of_comp_eq k g.naturality
      (canonicalFourthDual.FamilyOver.simple (k := k) g) Y.iso Y.comp_eq).symm)

/-- Value. In the pivotal cover of a fusion category the dimension of `(V, ψ)`, read in `C`,
is the quantum trace of `ψ`. -/
theorem dim_val_of_isFusion (Y : (PivotalCover k C).1) :
    (PivotalCategoryB.dim Y).1 = quantumTraceB Y.iso.hom := by
  rw [← dim_rightDual k Y]
  exact (dim_rightDual_val Y).1

/-- Property. The pivotal cover of a fusion category is spherical: the left and the right
trace of every endomorphism agree. -/
theorem isSpherical : IsSpherical (PivotalCover k C).1 :=
  ⟨fun {Y} f => Subtype.ext (by
    have h := (comp_eq_iff k (canonicalFourthDual.family k C) Y.iso).1 Y.comp_eq f.1
    rw [quantumTrace_mate_eq_loop] at h
    refine Eq.trans ?_ (congrArg (fun a : Y.obj ⟶ ((Y.objᘁ : C)ᘁ : C) =>
      η_ Y.obj (Y.objᘁ : C) ≫ (f.1 ≫ a) ▷ (Y.objᘁ : C) ≫
        ε_ (Y.objᘁ : C) ((Y.objᘁ : C)ᘁ : C)) (PivotalCover.Obj.pivotalIso_hom_val Y)).symm
    change η_ (Y.objᘁ : C) ((Y.objᘁ : C)ᘁ : C) ≫ (Y.objᘁ : C) ◁ (Y.iso.inv ≫ f.1) ≫
        ε_ Y.obj (Y.objᘁ : C) =
      η_ Y.obj (Y.objᘁ : C) ≫ (f.1 ≫ Y.iso.hom) ▷ (Y.objᘁ : C) ≫
        ε_ (Y.objᘁ : C) ((Y.objᘁ : C)ᘁ : C)
    exact h.symm)⟩

/-- Value. The object `(V, -ψ)` has the opposite dimension. -/
theorem dim_neg (Y : (PivotalCover k C).1) :
    (PivotalCategoryB.dim (neg k Y)).1 = -(PivotalCategoryB.dim Y).1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [dim_val, dim_val]
  change quantumTraceB ((-Y.iso.inv)ᘁ) = -quantumTraceB (Y.iso.invᘁ)
  rw [← neg_one_smul k Y.iso.inv, rightAdjointMate_smul, quantumTrace_const_smul, neg_one_smul]

/-- Property. The dimension of an object of the pivotal cover over a simple object is not
zero. -/
theorem dim_ne_zero_of_simple (Y : (PivotalCover k C).1) [Simple Y.obj] :
    (PivotalCategoryB.dim Y).1 ≠ 0 := by
  rw [dim_val_of_isFusion k Y]
  exact quantumTrace_hom_ne_zero k Y.iso

end Cover

end Generic

/-! ### Vector spaces -/

section Vec

variable (K : Type u) [Field K] [IsAlgClosed K]

/-- Example. The category of finite-dimensional vector spaces over an algebraically closed
field has a canonical isomorphism with the fourth dual. -/
theorem nonempty_canonicalFourthDual_fgModuleCat :
    Nonempty (canonicalFourthDual.Family (FGModuleCat.{u} K)) := by
  obtain ⟨P, -⟩ := fgModuleCat_exists_pivotalCategory (K := K)
  let := P
  have := fgModuleCat_isSpherical (K := K)
  have := fgModuleCat_isFusion (k := K)
  exact ⟨ofSpherical K⟩

variable [PivotalCategoryB (FGModuleCat.{u} K)]

omit [IsAlgClosed K] in
/-- Value. For vector spaces, the object `(V, j_V)` of the pivotal cover, with `j_V` the
pivotal isomorphism of `V`, has the dimension of `V`, as a multiple of the identity of the
unit, as its dimension. -/
theorem dim_fgModuleCat (g : canonicalFourthDual.Family (FGModuleCat.{u} K))
    (Y : PivotalCover.Obj g) (hY : Y.iso = PivotalCategoryB.pivotalIso Y.obj) :
    (PivotalCategoryB.dim Y).1 = (Module.finrank K Y.obj : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  have h : (PivotalCategoryB.dim Y).1 = PivotalCategoryB.leftTrace (𝟙 Y.obj) := by
    change η_ (Y.objᘁ : FGModuleCat.{u} K) _ ≫ (Y.objᘁ : FGModuleCat.{u} K) ◁
      (Y.iso.inv ≫ 𝟙 Y.obj) ≫ ε_ Y.obj (Y.objᘁ : FGModuleCat.{u} K) = _
    rw [hY]
    rfl
  rw [h, fgModuleCat_pivotal_leftTrace, FGModuleCat.hom_hom_id, LinearMap.trace_id]

attribute [local instance] fgModuleCat_isFusion in
/-- Value. The pivotal cover of the category of vector spaces has an object of dimension `3`
and an object of dimension `-3`. -/
theorem exists_endScalar_dim_eq_three :
    (∃ Y : (PivotalCover K (FGModuleCat.{u} K)).1, endScalar K (PivotalCategoryB.dim Y).1 = 3) ∧
      ∃ Y : (PivotalCover K (FGModuleCat.{u} K)).1, endScalar K (PivotalCategoryB.dim Y).1 = -3 := by
  have := fgModuleCat_isSpherical (K := K)
  let Y : (PivotalCover K (FGModuleCat.{u} K)).1 :=
    PivotalCover.Obj.mk (FGModuleCat.of K (Fin 3 → K)) (PivotalCategoryB.pivotalIso _)
      (canonicalFourthDual_iso_hom_of_spherical K _).symm
  have h3 : ((Module.finrank K (Fin 3 → K) : ℕ) : K) = 3 := by
    rw [Module.finrank_fin_fun]
    norm_num
  have hY : (PivotalCategoryB.dim Y).1 = (3 : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) :=
    (dim_fgModuleCat K _ Y rfl).trans
      (congrArg (fun c : K => c • 𝟙 (𝟙_ (FGModuleCat.{u} K))) h3)
  have hY' : (PivotalCategoryB.dim (neg K Y)).1 = (-3 : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) :=
    (dim_neg K Y).trans ((congrArg Neg.neg hY).trans (neg_smul _ _).symm)
  exact ⟨⟨Y, (congrArg (endScalar K) hY).trans
      (endScalar_smul_id K (fgModuleCat_id_unit_ne_zero K) _)⟩,
    ⟨neg K Y, (congrArg (endScalar K) hY').trans
      (endScalar_smul_id K (fgModuleCat_id_unit_ne_zero K) _)⟩⟩

end Vec

/-! ### Further properties of the cover -/

section More

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- Value. The square of the dimension of an object `(V, ψ)` of the pivotal cover over a simple
object `V` is the squared norm of `V`: the product of the quantum traces of `a` and of the dual of
`a⁻¹`, for any isomorphism `a : V ≅ Vᘁᘁ`. -/
theorem dim_comp_dim (Y : (PivotalCover k C).1) [Simple Y.obj] (a : Y.obj ≅ ((Y.objᘁ : C)ᘁ : C)) :
    (PivotalCategoryB.dim Y).1 ≫ (PivotalCategoryB.dim Y).1 =
      quantumTraceB a.hom ≫ quantumTraceB (a.invᘁ) := by
  rw [dim_val_of_isFusion k Y]
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k Y.obj)
    (a.hom ≫ Y.iso.inv)
  have hf : a.hom = c • Y.iso.hom := by
    rw [← Category.comp_id a.hom, ← Y.iso.inv_hom_id, ← Category.assoc, ← hc, Linear.smul_comp,
      Category.id_comp]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hf
    exact id_nonzero Y.obj (by rw [← a.hom_inv_id, hf, Limits.zero_comp])
  have hinv : a.inv = c⁻¹ • Y.iso.inv := by
    rw [← cancel_epi a.hom, a.hom_inv_id, hf, Linear.smul_comp, Linear.comp_smul, smul_smul,
      mul_inv_cancel₀ hc0, one_smul, Y.iso.hom_inv_id]
  rw [hf, hinv, rightAdjointMate_smul, quantumTrace_const_smul, quantumTrace_const_smul,
    quantumTrace_mate_inv_eq_of_comp_eq k (g := (canonicalFourthDual.family k C).iso)
      (canonicalFourthDual.family k C).naturality (canonicalFourthDual.family k C).simple Y.iso
      Y.comp_eq,
    Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  rfl

/-- Value. In a pivotal fusion category, if the isomorphism of an object `(V, ψ)` of the pivotal
cover is the pivotal isomorphism of `V`, the isomorphism of its dual is the pivotal isomorphism
of `Vᘁ`. -/
theorem dual_iso_hom_eq_pivotalIso [PivotalCategoryB C] (g : canonicalFourthDual.Family C)
    (Y : PivotalCover.Obj g) (hY : Y.iso = PivotalCategoryB.pivotalIso Y.obj) :
    (Yᘁ).iso.hom = (PivotalCategoryB.pivotalIso (Y.objᘁ : C)).hom := by
  have h1 := PivotalCategoryB.pivotalIso_rightDual_hom_comp Y.obj
  have h2 : (PivotalCategoryB.pivotalIso Y.obj).homᘁ ≫ (PivotalCategoryB.pivotalIso Y.obj).invᘁ =
      𝟙 _ := by
    rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  change Y.iso.invᘁ = _
  rw [hY, ← Category.comp_id (PivotalCategoryB.pivotalIso (Y.objᘁ : C)).hom, ← h2,
    ← Category.assoc, h1, Category.id_comp]

omit [IsAlgClosed k] [Linear k C] [IsFusion k C] in
/-- Property. Isomorphic objects of the pivotal cover have duals of the same dimension. -/
theorem dim_rightDual_eq_of_iso {g : canonicalFourthDual.Family C} (Y Z : PivotalCover.Obj g)
    (e : Y ≅ Z) :
    PivotalCategoryB.dim Yᘁ = PivotalCategoryB.dim Zᘁ :=
  Subtype.ext (by
    rw [(dim_rightDual_val Y).1, (dim_rightDual_val Z).1]
    exact quantumTrace_eq_of_iso_comp_eq
      ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id, congrArg Subtype.val e.inv_hom_id⟩
      Y.iso.hom Z.iso.hom e.hom.2)

/-- Property. A morphism of the underlying objects is a morphism of the pivotal cover exactly when
it commutes with the isomorphisms to the double duals. -/
theorem exists_hom_iff {g : canonicalFourthDual.Family C} (Y Z : PivotalCover.Obj g)
    (f : Y.obj ⟶ Z.obj) :
    (∃ F : Y ⟶ Z, F.1 = f) ↔ f ≫ Z.iso.hom = Y.iso.hom ≫ (fᘁ)ᘁ :=
  ⟨fun ⟨F, hF⟩ => hF ▸ F.2, fun h => ⟨⟨f, h⟩, rfl⟩⟩

end More

/-! ### Values on vector spaces -/

section VecValues

variable {K : Type u} [Field K] [IsAlgClosed K]

attribute [local instance] fgModuleCat_isFusion

/-- Value. For vector spaces over an algebraically closed field the canonical isomorphism
with the fourth dual is the composite `V → Vᘁᘁ → Vᘁᘁᘁᘁ` of the evaluation maps. -/
theorem iso_hom_fgModuleCat (g : canonicalFourthDual.Family (FGModuleCat.{u} K))
    (V : FGModuleCat.{u} K) :
    (g.iso V).hom.hom.hom =
      Module.Dual.eval K (Module.Dual K (Module.Dual K V)) ∘ₗ Module.Dual.eval K V := by
  obtain ⟨P, hP⟩ := fgModuleCat_exists_pivotalCategory (K := K)
  let _ := P
  have := fgModuleCat_isSpherical (K := K)
  have h1 : ((PivotalCategoryB.pivotalIso V).homᘁ)ᘁ =
      (PivotalCategoryB.pivotalIso ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K)).hom :=
    ((cancel_epi (PivotalCategoryB.pivotalIso V).hom).mp
      (PivotalCategoryB.pivotalIso_naturality (PivotalCategoryB.pivotalIso V).hom)).symm
  rw [iso_hom_eq_of_spherical K g V, h1, FGModuleCat.hom_hom_comp, hP, hP]
  rfl

/-- Value. For vector spaces over an algebraically closed field the canonical isomorphism of
the category with the fourth dual is the composite of the evaluation maps. -/
theorem canonicalFourthDual_iso_hom_fgModuleCat (V : FGModuleCat.{u} K) :
    (canonicalFourthDual K (FGModuleCat.{u} K) V).hom.hom.hom =
      Module.Dual.eval K (Module.Dual K (Module.Dual K V)) ∘ₗ Module.Dual.eval K V :=
  iso_hom_fgModuleCat _ V

/-- Value. The dimension of the object `(V, ψ)` of the pivotal cover of vector spaces, with
`ψ` the evaluation map, is the dimension of `V`. -/
theorem dim_fgModuleCat_eval (Y : (PivotalCover K (FGModuleCat.{u} K)).1)
    (hY : Y.iso.hom.hom.hom = Module.Dual.eval K Y.obj) :
    (PivotalCategoryB.dim Y).1 = (Module.finrank K Y.obj : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  rw [dim_val]
  have h1 : Y.iso = fgModuleCatDoubleDualIso K Y.obj := Iso.ext (FGModuleCat.hom_ext hY)
  have h2 := fgModuleCat_loop_left K Y.obj (𝟙 Y.obj)
  rw [Category.comp_id, FGModuleCat.hom_hom_id, LinearMap.trace_id] at h2
  rw [← h2, ← h1, ← quantumTrace_mate_eq_loop]

end VecValues

/-! ### The pointed category of a bicharacter -/

section Pointed

open Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- Example. The pointed category of a bicharacter has a canonical isomorphism with the fourth dual:
the isomorphisms of scalar `1`. -/
theorem exists_canonicalFourthDual_pointed :
    ∃ g : canonicalFourthDual.Family (Pointed b), ∀ x : Pointed b, scalar (g.iso x).hom = 1 := by
  refine ⟨⟨fun x => isoOfUnit 1 (by simp), ?_, ?_, ?_⟩,
    fun x => by simp [canonicalFourthDual.Family.iso]⟩
  · intro x y f
    exact hom_ext (by simp [mul_comm])
  · intro x y
    exact hom_ext (by simp [scalar_doubleDualTensorHom])
  · refine ⟨fun x => isoOfUnit 1 (by simp), fun {x y} f => hom_ext (by simp [mul_comm]),
      fun x _ => hom_ext (by simp [quantumTraceB]), fun x => hom_ext (by simp)⟩

/-- Property. In the pointed category of a bicharacter, the scalar of the canonical isomorphism with
the fourth dual is multiplicative in the object. -/
theorem scalar_iso_tensor_pointed (g : canonicalFourthDual.Family (Pointed b)) (x y : Pointed b) :
    scalar (g.iso (x ⊗ y)).hom = scalar (g.iso x).hom * scalar (g.iso y).hom := by
  have h := congrArg scalar (g.tensor x y)
  simpa [scalar_doubleDualTensorHom] using h

/-- Value. In the pointed category of a bicharacter, the dimension of an object `(x, ψ)` of the
pivotal cover is the scalar of `ψ⁻¹`, and the dimension of its dual is the scalar of `ψ`. -/
theorem scalar_dim_pointed {g : canonicalFourthDual.Family (Pointed b)} (Y : PivotalCover.Obj g) :
    scalar (PivotalCategoryB.dim Y).1 = scalar Y.iso.inv ∧
      scalar (PivotalCategoryB.dim Yᘁ).1 = scalar Y.iso.hom := by
  have h1 : scalar (quantumTraceB (Y.iso.invᘁ)) = scalar Y.iso.inv := by simp [quantumTraceB]
  have h2 : scalar (quantumTraceB Y.iso.hom) = scalar Y.iso.hom := by simp [quantumTraceB]
  exact ⟨(congrArg scalar (dim_val Y)).trans h1,
    (congrArg scalar (dim_rightDual_val Y).1).trans h2⟩

/-- Example. For every character `χ` of the group of degrees, the isomorphisms `x ≅ xᘁᘁᘁᘁ` of scalar
`χ (deg x)` are natural and compatible with the tensor product. -/
theorem exists_natural_monoidal_pointed (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    ∃ h : ∀ x : Pointed b, x ≅ ((((xᘁ : Pointed b)ᘁ : Pointed b)ᘁ : Pointed b)ᘁ : Pointed b),
      (∀ {x y : Pointed b} (f : x ⟶ y), f ≫ (h y).hom = (h x).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ) ∧
      (∀ x y : Pointed b, (h (x ⊗ y)).hom ≫ ((doubleDualTensorHom x y)ᘁ)ᘁ ≫
          doubleDualTensorHom ((xᘁ : Pointed b)ᘁ : Pointed b) ((yᘁ : Pointed b)ᘁ : Pointed b) =
        (h x).hom ⊗ₘ (h y).hom) ∧
      ∀ x : Pointed b, scalar (h x).hom = χ x.deg := by
  refine ⟨fun x => isoOfUnit (χ x.deg) (by simp), ?_, ?_, fun x => by simp⟩
  · intro x y f
    by_cases h : x.deg = y.deg
    · exact hom_ext (by simp [h, mul_comm])
    · exact hom_ext (by simp [scalar_eq_zero f h])
  · intro x y
    exact hom_ext (by simp [scalar_doubleDualTensorHom, hχ])

end Pointed

section PointedField

open Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

/-- Value. Over a field, the canonical isomorphism of the pointed category of a bicharacter with the
fourth dual has scalar `1` at every object. -/
theorem scalar_iso_pointed (g : canonicalFourthDual.Family (Pointed b)) (x : Pointed b) :
    scalar (g.iso x).hom = 1 := by
  obtain ⟨t, -, ht, hg⟩ := g.2.2.2
  have h1 : ∀ y : Pointed b, scalar (t y).hom = 1 := fun y => by
    have h := congrArg scalar (ht y)
    simpa [quantumTraceB] using h
  have h2 : scalar (t (xᘁ : Pointed b)).hom * scalar (t (xᘁ : Pointed b)).inv = 1 := by
    rw [← scalar_comp, Iso.hom_inv_id, scalar_id]
  have h3 := congrArg scalar (hg x)
  rw [h1, one_mul] at h2
  simpa [h1, h2] using h3

/-- Non-example. Over a field, a natural family of isomorphisms with the fourth dual that is
compatible with the tensor product need not be canonical: the family of scalars `χ (deg x)` of a
nontrivial character `χ` is not. -/
theorem not_exists_canonicalFourthDual_scalar_eq (χ : G → kˣ) (u : G) (hu : χ u ≠ 1) :
    ¬∃ g : canonicalFourthDual.Family (Pointed b),
      ∀ x : Pointed b, scalar (g.iso x).hom = χ x.deg := by
  rintro ⟨g, hg⟩
  have h := hg ⟨u⟩
  rw [scalar_iso_pointed] at h
  exact hu (Units.ext h.symm)

/-- Value. Over a field, the isomorphism of an object of the pivotal cover of the pointed category
of a bicharacter has scalar `1` or `-1`. -/
theorem scalar_iso_hom_pointed {g : canonicalFourthDual.Family (Pointed b)}
    (Y : PivotalCover.Obj g) :
    scalar Y.iso.hom = 1 ∨ scalar Y.iso.hom = -1 := by
  have h := congrArg scalar Y.comp_eq
  rw [scalar_iso_pointed] at h
  exact mul_self_eq_one_iff.mp (by simpa using h)

/-- Example. Over a field, every object of the pointed category of a bicharacter underlies two
objects of the pivotal cover, with isomorphisms of scalars `1` and `-1`. -/
theorem exists_pivotalCover_pointed (g : canonicalFourthDual.Family (Pointed b)) (x : Pointed b) :
    ∃ Y Z : PivotalCover.Obj g, Y.obj = x ∧ Z.obj = x ∧ scalar Y.iso.hom = 1 ∧
      scalar Z.iso.hom = -1 := by
  refine ⟨PivotalCover.Obj.mk x (isoOfUnit 1 (by simp)) ?_,
    PivotalCover.Obj.mk x (isoOfUnit (-1) (by simp)) ?_, rfl, rfl,
    (scalar_isoOfUnit_hom 1 _).trans (by simp), (scalar_isoOfUnit_hom (-1) _).trans (by simp)⟩
  · exact hom_ext (by simp [scalar_iso_pointed])
  · exact hom_ext (by simp [scalar_iso_pointed])

/-- Non-example. Over a field, an object of the pointed category with an isomorphism to its double
dual whose scalar does not square to `1` is not an object of the pivotal cover. -/
theorem not_exists_pivotalCover_pointed {g : canonicalFourthDual.Family (Pointed b)} (c : k)
    (hc : c * c ≠ 1) : ¬∃ Y : PivotalCover.Obj g, scalar Y.iso.hom = c := by
  rintro ⟨Y, rfl⟩
  rcases scalar_iso_hom_pointed Y with h | h <;> simp [h] at hc

/-- Value. Over a field, the dimension of an object of the pivotal cover of the pointed category of
a bicharacter has scalar `1` or `-1`. -/
theorem scalar_dim_pointed_eq {g : canonicalFourthDual.Family (Pointed b)}
    (Y : PivotalCover.Obj g) :
    scalar (PivotalCategoryB.dim Y).1 = 1 ∨ scalar (PivotalCategoryB.dim Y).1 = -1 := by
  rw [(scalar_dim_pointed Y).1]
  have h : scalar Y.iso.hom * scalar Y.iso.inv = 1 := by
    rw [← scalar_comp, Iso.hom_inv_id, scalar_id]
  rcases scalar_iso_hom_pointed Y with h1 | h1
  · left
    rw [h1, one_mul] at h
    exact h
  · right
    rw [h1, neg_one_mul, neg_eq_iff_eq_neg] at h
    exact h

/-- Property. Over a field, two objects of the pivotal cover of the pointed category of a
bicharacter are isomorphic exactly when they have the same degree and their isomorphisms have the
same scalar; so the objects with scalars `1` and `-1` over one object are not isomorphic when
`1 ≠ -1`. -/
theorem nonempty_iso_pointed_iff {g : canonicalFourthDual.Family (Pointed b)}
    (Y Z : PivotalCover.Obj g) :
    Nonempty (Y ≅ Z) ↔ Y.obj.deg = Z.obj.deg ∧ scalar Y.iso.hom = scalar Z.iso.hom := by
  constructor
  · rintro ⟨e⟩
    have h1 : scalar e.hom.1 * scalar e.inv.1 = 1 :=
      congrArg (fun f : Y ⟶ Y => scalar f.1) e.hom_inv_id
    have hne : scalar e.hom.1 ≠ 0 := left_ne_zero_of_mul_eq_one h1
    have hdeg : Y.obj.deg = Z.obj.deg := by
      by_contra h
      exact hne (scalar_eq_zero e.hom.1 h)
    refine ⟨hdeg, ?_⟩
    have h2 := congrArg scalar e.hom.2
    simp only [scalar_comp, scalar_rightAdjointMate] at h2
    exact (mul_left_cancel₀ hne (by rw [h2, mul_comm])).symm
  · rintro ⟨hdeg, hs⟩
    refine ⟨⟨⟨ofScalar 1 hdeg, hom_ext ?_⟩, ⟨ofScalar 1 hdeg.symm, hom_ext ?_⟩, ?_, ?_⟩⟩
    · simp [hs]
    · simp [hs]
    · apply Subtype.ext
      change ofScalar 1 hdeg ≫ ofScalar 1 hdeg.symm = 𝟙 Y.obj
      exact hom_ext (by simp)
    · apply Subtype.ext
      change ofScalar 1 hdeg.symm ≫ ofScalar 1 hdeg = 𝟙 Z.obj
      exact hom_ext (by simp)

end PointedField

/-! ### The category and the tensor product of the cover -/

section Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] {g : canonicalFourthDual.Family C}

/-- Value. The tensor product of two objects of the pivotal cover lies over the tensor product
of the underlying objects, and the unit object over the unit object. -/
theorem tensor_obj (Y Z : PivotalCover.Obj g) :
    (Y ⊗ Z).obj = Y.obj ⊗ Z.obj ∧ (𝟙_ (PivotalCover.Obj g)).obj = 𝟙_ C :=
  ⟨rfl, rfl⟩

/-- Value. The isomorphism of a tensor product `(V, ψ) ⊗ (W, φ)`, followed by the comparison
`(V ⊗ W)ᘁᘁ ⟶ Vᘁᘁ ⊗ Wᘁᘁ` of double duals, is `ψ ⊗ φ`. -/
theorem tensor_iso_hom_comp (Y Z : PivotalCover.Obj g) :
    (Y ⊗ Z).iso.hom ≫ doubleDualTensorHom Y.obj Z.obj = Y.iso.hom ⊗ₘ Z.iso.hom := by
  change ((Y.iso.hom ⊗ₘ Z.iso.hom) ≫ inv (doubleDualTensorHom Y.obj Z.obj)) ≫ _ = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Property. The identities, the composition and the tensor products of morphisms of the
pivotal cover are those of the underlying objects. -/
theorem val_eq {X Y Z : PivotalCover.Obj g} (F : X ⟶ Y) (G : Y ⟶ Z) (W : PivotalCover.Obj g) :
    (𝟙 X : X ⟶ X).1 = 𝟙 X.obj ∧ (F ≫ G).1 = F.1 ≫ G.1 ∧ (W ◁ F).1 = W.obj ◁ F.1 ∧
      (F ▷ W).1 = F.1 ▷ W.obj ∧ (F ⊗ₘ G).1 = F.1 ⊗ₘ G.1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Property. The associators and the unitors of the pivotal cover are those of the underlying
objects. -/
theorem associator_val_eq (X Y Z : PivotalCover.Obj g) :
    (α_ X Y Z).hom.1 = (α_ X.obj Y.obj Z.obj).hom ∧ (λ_ X).hom.1 = (λ_ X.obj).hom ∧
      (ρ_ X).hom.1 = (ρ_ X.obj).hom :=
  ⟨rfl, rfl, rfl⟩

/-- Value. In a pivotal category the objects `(V, j_V)`, with `j` the pivotal structure, are
closed under the tensor product of the pivotal cover. -/
theorem tensor_iso_eq_pivotalIso [PivotalCategoryB C] (Y Z : PivotalCover.Obj g)
    (hY : Y.iso = PivotalCategoryB.pivotalIso Y.obj)
    (hZ : Z.iso = PivotalCategoryB.pivotalIso Z.obj) :
    (Y ⊗ Z).iso = PivotalCategoryB.pivotalIso (Y.obj ⊗ Z.obj) := by
  apply Iso.ext
  refine (cancel_mono (doubleDualTensorHom Y.obj Z.obj)).1 ((tensor_iso_hom_comp Y Z).trans ?_)
  rw [hY, hZ]
  exact (PivotalCategoryB.pivotalIso_tensor Y.obj Z.obj).symm

/-- Property. Over a pivotal category with pivotal structure `j`, the canonical pivotal
structure of the cover at `(V, ψ)` is `j_V` exactly when `ψ = j_V`: it is `ψ`, and not the
pivotal structure of the underlying category. -/
theorem pivotalIso_hom_val_eq_iff [PivotalCategoryB C] (Y : PivotalCover.Obj g) :
    (PivotalCategoryB.pivotalIso Y).hom.1 = (PivotalCategoryB.pivotalIso Y.obj).hom ↔
      Y.iso = PivotalCategoryB.pivotalIso Y.obj :=
  ⟨fun h => Iso.ext ((PivotalCover.Obj.pivotalIso_hom_val Y).symm.trans h),
    fun h => (PivotalCover.Obj.pivotalIso_hom_val Y).trans (congrArg Iso.hom h)⟩

/-- Value. The unit object of the pivotal cover has dimension the identity. -/
theorem dim_tensorUnit :
    PivotalCategoryB.dim (𝟙_ (PivotalCover.Obj g)) = 𝟙 (𝟙_ (PivotalCover.Obj g)) ∧
      (PivotalCategoryB.dim (𝟙_ (PivotalCover.Obj g))).1 = 𝟙 (𝟙_ C) :=
  have h : PivotalCategoryB.dim (𝟙_ (PivotalCover.Obj g)) = 𝟙 (𝟙_ (PivotalCover.Obj g)) :=
    PivotalCategoryB.dim_unit
  ⟨h, congrArg Subtype.val h⟩

end Monoidal

section PointedMonoidal

open Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- Value. In the pointed category of a bicharacter, the scalar of the isomorphism of a tensor
product of objects of the pivotal cover is the product of the scalars of the isomorphisms. -/
theorem scalar_tensor_iso_hom_pointed {g : canonicalFourthDual.Family (Pointed b)}
    (Y Z : PivotalCover.Obj g) :
    scalar (Y ⊗ Z).iso.hom = scalar Y.iso.hom * scalar Z.iso.hom := by
  have h : scalar (Y ⊗ Z).iso.hom * scalar (doubleDualTensorHom Y.obj Z.obj) =
      scalar Y.iso.hom * scalar Z.iso.hom := congrArg scalar (tensor_iso_hom_comp Y Z)
  rwa [scalar_doubleDualTensorHom, mul_one] at h

/-- Value. In the pointed category of a bicharacter, the dimension of a tensor product of objects
of the pivotal cover is the product of the dimensions. -/
theorem scalar_dim_tensor_pointed {g : canonicalFourthDual.Family (Pointed b)}
    (Y Z : PivotalCover.Obj g) :
    scalar (PivotalCategoryB.dim (Y ⊗ Z)).1 =
      scalar (PivotalCategoryB.dim Y).1 * scalar (PivotalCategoryB.dim Z).1 := by
  rw [(scalar_dim_pointed (Y ⊗ Z)).1, (scalar_dim_pointed Y).1, (scalar_dim_pointed Z).1]
  have h1 := scalar_tensor_iso_hom_pointed Y Z
  have hY : scalar Y.iso.hom * scalar Y.iso.inv = 1 :=
    (scalar_comp _ _).symm.trans ((congrArg scalar Y.iso.hom_inv_id).trans (scalar_id _))
  have hZ : scalar Z.iso.hom * scalar Z.iso.inv = 1 :=
    (scalar_comp _ _).symm.trans ((congrArg scalar Z.iso.hom_inv_id).trans (scalar_id _))
  have hYZ : scalar (Y ⊗ Z).iso.inv * scalar (Y ⊗ Z).iso.hom = 1 :=
    (scalar_comp _ _).symm.trans ((congrArg scalar (Y ⊗ Z).iso.inv_hom_id).trans (scalar_id _))
  calc scalar (Y ⊗ Z).iso.inv
      = scalar (Y ⊗ Z).iso.inv * ((scalar Y.iso.hom * scalar Y.iso.inv) *
          (scalar Z.iso.hom * scalar Z.iso.inv)) := by rw [hY, hZ, mul_one, mul_one]
    _ = (scalar (Y ⊗ Z).iso.inv * (scalar Y.iso.hom * scalar Z.iso.hom)) *
          (scalar Y.iso.inv * scalar Z.iso.inv) := by ring
    _ = scalar Y.iso.inv * scalar Z.iso.inv := by rw [← h1, hYZ, one_mul]

/-- Value. In the pointed category of a bicharacter, the isomorphism of the unit object of the
pivotal cover has scalar `1`. -/
theorem scalar_tensorUnit_iso_hom_pointed {g : canonicalFourthDual.Family (Pointed b)} :
    scalar (𝟙_ (PivotalCover.Obj g)).iso.hom = 1 := by
  have h : scalar (PivotalCategoryB.dim (𝟙_ (PivotalCover.Obj g))).1 = 1 :=
    (congrArg scalar (dim_tensorUnit (g := g)).2).trans (scalar_id _)
  rw [(scalar_dim_pointed _).1] at h
  have h2 : scalar (𝟙_ (PivotalCover.Obj g)).iso.hom *
      scalar (𝟙_ (PivotalCover.Obj g)).iso.inv = 1 :=
    (scalar_comp _ _).symm.trans
      ((congrArg scalar (𝟙_ (PivotalCover.Obj g)).iso.hom_inv_id).trans (scalar_id _))
  rwa [h, mul_one] at h2

end PointedMonoidal

/-! ### The cover is a fusion category, twice as large

The morphisms of the cover are added and multiplied by scalars in `C`. The functor that sends
`(V, ψ)` to `V` with its two-sided dual `Vᘁ`, the second pairing being given by `ψ`, is a linear
monoidal equivalence onto the category of the objects of `C` with a two-sided dual on which the
two traces agree. Hence, in characteristic different from `2`, the cover is a fusion category,
and its global dimension is twice that of `C`. -/

section Linear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- Value. The morphisms of the pivotal cover are added and multiplied by scalars as the
underlying morphisms of `C`, and the zero morphism of the cover lies over the zero morphism:
the additive and the linear structure of the cover are those of `C`. -/
theorem add_val {X Y : (PivotalCover k C).1} (f h : X ⟶ Y) (c : k) :
    (f + h).1 = f.1 + h.1 ∧ (c • f).1 = c • f.1 ∧ (0 : X ⟶ Y).1 = 0 :=
  haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  haveI := IsMultitensor.monoidalLinear (k := k) (C := C)
  ⟨rfl, PivotalCover.Obj.smul_val k c f, rfl⟩

end Linear

section Bridge

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [IsFusion k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- Property. The isomorphism `ψ` of an object `(V, ψ)` of the pivotal cover is balanced: the
two traces which it defines on the endomorphisms of `V` agree. -/
theorem isBalancedIso_iso {g : canonicalFourthDual.FamilyOver k C} (X : PivotalCover.Obj g) :
    IsBalancedIso X.iso :=
  (isBalancedIso_iff_comp_doubleMate_eq k g.naturality g.simple X.iso).2 X.comp_eq

/-- The functor from the pivotal cover to the category of objects with a two-sided dual on
which the two traces agree: it sends `(V, ψ)` to `V` with the dual `Vᘁ`, whose second pairing
is given by `ψ`, and is the identity on the underlying morphisms. -/
def toSphericalCover (g : canonicalFourthDual.FamilyOver k C) :
    PivotalCover.Obj g ⥤ SphericalCover C where
  obj X := SphericalCover.ofIso X.iso (isBalancedIso_iso k X)
  map f := ⟨f.1, (SphericalCover.matesAgree_congrRight_iff _ _ _).2 f.2⟩

instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).Faithful where
  map_injective h := Subtype.ext (congrArg SphericalCover.Hom.hom h)

instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).Full where
  map_surjective m :=
    ⟨⟨m.hom, (SphericalCover.matesAgree_congrRight_iff _ _ _).1 m.agree⟩, rfl⟩

instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).EssSurj where
  mem_essImage A := by
    obtain ⟨ψ, h, ⟨e⟩⟩ := SphericalCover.exists_iso_ofIso A
    exact ⟨PivotalCover.Obj.mk A.obj ψ
      ((isBalancedIso_iff_comp_doubleMate_eq k g.naturality g.simple ψ).1 h), ⟨e.symm⟩⟩

instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).IsEquivalence where

instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).Additive where
  map_add := rfl

instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).Linear k where
  map_smul f r := SphericalCover.hom_ext (PivotalCover.Obj.smul_val k r f)

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The monoidal structure of the functor to the spherical cover: both comparisons are
identities of the underlying objects. -/
noncomputable instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := SphericalCover.unitIsoOfIso (PivotalCover.unitIso C)
        (isBalancedIso_iso k (𝟙_ (PivotalCover.Obj g))) rfl
      μIso := fun X Y => SphericalCover.tensorIsoOfIso X.iso Y.iso (X ⊗ Y).iso
        (isBalancedIso_iso k X) (isBalancedIso_iso k Y) (by
        change ((X.iso.hom ⊗ₘ Y.iso.hom) ≫ inv (doubleDualTensorHom X.obj Y.obj)) ≫ _ = _
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
      μIso_hom_natural_left := fun {X₁ X₂} f Y => SphericalCover.hom_ext (by
        change f.1 ▷ Y.obj ≫ 𝟙 (X₂.obj ⊗ Y.obj) = 𝟙 (X₁.obj ⊗ Y.obj) ≫ f.1 ▷ Y.obj
        rw [Category.comp_id, Category.id_comp])
      μIso_hom_natural_right := fun {Y₁ Y₂} X f => SphericalCover.hom_ext (by
        change X.obj ◁ f.1 ≫ 𝟙 (X.obj ⊗ Y₂.obj) = 𝟙 (X.obj ⊗ Y₁.obj) ≫ X.obj ◁ f.1
        rw [Category.comp_id, Category.id_comp])
      associativity := fun X Y Z => SphericalCover.hom_ext (by
        change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 ((X.obj ⊗ Y.obj) ⊗ Z.obj) ≫
            (α_ X.obj Y.obj Z.obj).hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫
            𝟙 (X.obj ⊗ (Y.obj ⊗ Z.obj))
        simp)
      left_unitality := fun X => SphericalCover.hom_ext (by
        change (λ_ X.obj).hom = 𝟙 (𝟙_ C) ▷ X.obj ≫ 𝟙 (𝟙_ C ⊗ X.obj) ≫ (λ_ X.obj).hom
        simp)
      right_unitality := fun X => SphericalCover.hom_ext (by
        change (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X.obj ⊗ 𝟙_ C) ≫ (ρ_ X.obj).hom
        simp) }

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Property. The pivotal cover of a fusion category, with its additive and linear structures,
those of the underlying morphisms, is tensor equivalent to the category of its objects with a
two-sided dual on which the two traces agree. -/
theorem isTensorEquivalent_sphericalCover :
    haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    haveI := IsMultitensor.monoidalLinear (k := k) (C := C)
    IsTensorEquivalent k (PivotalCover k C).1 (SphericalCover C) :=
  haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  haveI := IsMultitensor.monoidalLinear (k := k) (C := C)
  ⟨toSphericalCover k (canonicalFourthDual.family k C), inferInstance,
    IsTensorFunctor.of_isEquivalence _, inferInstance⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Property. In characteristic different from `2` the pivotal cover of a fusion category,
with its additive and linear structures, those of the underlying morphisms, is a fusion
category. -/
theorem isFusion_pivotalCover (h2 : (2 : k) ≠ 0) : IsFusion k (PivotalCover k C).1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  exact (isTensorEquivalent_sphericalCover k).isFusion_iff.2 (SphericalCover.isFusion k h2)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Value. In characteristic different from `2` the pivotal cover of a fusion category `C` is
twice as large as `C`: its global dimension is twice the global dimension of `C`. -/
theorem globalDim_pivotalCover (h2 : (2 : k) ≠ 0) :
    globalDim k (PivotalCover k C).1 = 2 * globalDim k C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hS : IsFusion k (SphericalCover C) := SphericalCover.isFusion k h2
  have hP : IsFusion k (PivotalCover k C).1 := isFusion_pivotalCover k h2
  rw [← SphericalCover.globalDim_eq_two_mul k h2]
  exact (globalDim_eq_of_equivalence k (toSphericalCover k (canonicalFourthDual.family k C))).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Value. In characteristic different from `2` the pivotal cover of a fusion category `C` has
twice as many isomorphism classes of simple objects as `C`: a simple object of `C` has exactly
two lifts to the cover up to isomorphism, so the cover is a double cover and not a copy of
`C`. -/
theorem rank_pivotalCover (h2 : (2 : k) ≠ 0) : rank (PivotalCover k C).1 = 2 * rank C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [← SphericalCover.rank_eq_two_mul k h2]
  exact rank_eq_of_equivalence (toSphericalCover k (canonicalFourthDual.family k C)).asEquivalence

end Bridge

end TensorCat.PivotalCoverSanity
