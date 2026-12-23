/-
Tests for Hecke towers.
-/
import Canon.Lemmas.Published5.HeckeTowerKernel
import Canon.Lemmas.Published5.HeckeTowerObjects
import Canon.Lemmas.Published5.HeckeTowerOneRow
import Canon.Lemmas.Published5.VectorPowers
import Canon.Published5.HeckeMatrixUnit.Sanity
import Canon.Published5.KazhdanWenzl.HeckeTower

/-!
# Tests for Hecke towers

The automorphism of `X ⊗ X` satisfies the relations of the source and determines the tower. The
kernels are those of the action on the tensor powers of the vector comodule of quantum `SL(n)`, and
the object `X` determines the number `n`. The path idempotents are minimal, orthogonal, equivalent
for tableaux of the same shape, and obey the branching rule; the one of the column with two cells is
the idempotent that defines the tower. The objects of the Young diagrams are simple and follow the
Pieri rule.

Examples: the vector comodule of quantum `SL(n)`, for every `n`; the unit object, with one row.
Non-examples: an object with an endomorphism that is not a scalar; the vector comodule of quantum
`SL(n)` has no Hecke tower with another number of rows.
-/

namespace Published5.KazhdanWenzl

namespace HeckeTowerSanity

open CategoryTheory Limits MonoidalCategory BraidRep FrobeniusSchur HeckeAlgebraB.Seminormal
open QuantumGroup QuantumGroup.OqSL

universe w v u

section Relations

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {q : k} {hq : IsGeneric q}
  {n : ℕ} {X : C} (H : HeckeTower hq n X)

/-- The eigenvalues of the automorphism of `X ⊗ X` are `q` and `-1`. -/
theorem op_quadratic : (H.op.hom - q • 𝟙 (X ⊗ X)) ≫ (H.op.hom + 𝟙 (X ⊗ X)) = 0 := by
  simp only [Preadditive.sub_comp, Preadditive.comp_add, H.op_quadratic, Linear.smul_comp,
    Category.id_comp, Category.comp_id]
  module

/-- The automorphism of `X ⊗ X` satisfies the braid relation. -/
theorem op_braid :
    ((α_ X X X).inv ≫ H.op.hom ▷ X ≫ (α_ X X X).hom) ≫ X ◁ H.op.hom ≫
        (α_ X X X).inv ≫ H.op.hom ▷ X ≫ (α_ X X X).hom =
      X ◁ H.op.hom ≫ ((α_ X X X).inv ≫ H.op.hom ▷ X ≫ (α_ X X X).hom) ≫ X ◁ H.op.hom :=
  H.op_braid

/-- The automorphism of `X ⊗ X` determines the tower. -/
theorem eq_of_op_eq {H H' : HeckeTower hq n X} (h : H.op = H'.op) : H = H' :=
  HeckeTower.eq_of_op_eq h

include H in
/-- The endomorphisms of `X` are scalars. -/
theorem end_scalar (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X :=
  H.exists_eq_smul_id f

/-- The Hecke algebra acts faithfully on the tensor powers with at most `n` factors, and only on
these. -/
theorem faithful_iff (m : ℕ) : Function.Injective (H.hom m) ↔ m ≤ n :=
  H.hom_injective_iff m

include H in
/-- The object `X` determines the number of rows. -/
theorem rows_unique {q' : k} {hq' : IsGeneric q'} {n' : ℕ} (H' : HeckeTower hq' n' X) : n = n' :=
  H.rows_unique H'

include H in
/-- The dimension of the algebra of endomorphisms of a tensor power is the sum of the squares of the
numbers of standard tableaux of the Young diagrams with at most `n` rows. -/
theorem finrank_end (m : ℕ) [Fintype {μ : YoungDiagram // μ.card = m ∧ μ.colLen 0 ≤ n}] :
    Module.finrank k (tensorPow X m ⟶ tensorPow X m) =
      ∑ μ : {μ : YoungDiagram // μ.card = m ∧ μ.colLen 0 ≤ n},
        Nat.card (StandardYoungTableau μ.1) ^ 2 :=
  H.finrank_end m

include H in
/-- For at least two rows the algebra of endomorphisms of `X ⊗ X` has dimension two. -/
theorem finrank_end_two (hn : 2 ≤ n) : Module.finrank k (X ⊗ X ⟶ X ⊗ X) = 2 := by
  let e : tensorPow X 2 ≅ X ⊗ X := whiskerLeftIso X (ρ_ X)
  exact (Linear.homCongr k e e).symm.finrank_eq.trans ((H.finrank_end_eq_factorial_iff 2).2 hn)

/-- The Hecke algebra on the first `m` strands acts on the first `m` factors. -/
theorem hom_incl (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m) :
    (tensorPowShift X m).hom ≫ H.hom (m + 1) (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ m) x) =
      H.hom m x ▷ X ≫ (tensorPowShift X m).hom :=
  have key : ∀ {P Q : C} (e : P ⊗ X ≅ Q) (f : P ⟶ P) (g : Q ⟶ Q),
      g = e.inv ≫ f ▷ X ≫ e.hom → e.hom ≫ g = f ▷ X ≫ e.hom := by
    rintro P Q e f g rfl
    simp
  key _ _ _ (H.hom_incl m x)

/-- The Hecke algebra on the last `m` strands acts on the last `m` factors. -/
theorem hom_shiftOne (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m) :
    H.hom (m + 1) (HeckeAlgebraB.shiftOne (q - 1) q m x) = X ◁ H.hom m x :=
  H.hom_shiftOne m x

end Relations

section PathIdempotents

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {q : k} {hq : IsGeneric q}
  {n : ℕ} {X : C} (H : HeckeTower hq n X) {m : ℕ} {μ ν : YoungDiagram} (hμ : μ.card = m)

/-- A path idempotent is zero exactly when its tableau has more than `n` rows. -/
theorem idempotent_eq_zero_iff (T : StandardYoungTableau μ) :
    H.idempotent hμ T = 0 ↔ n < μ.colLen 0 :=
  H.hom_matrixUnit_self_eq_zero_iff hμ T

/-- The path idempotents of two tableaux of the same shape are orthogonal. -/
theorem idempotent_comp_of_ne {S T : StandardYoungTableau μ} (h : S ≠ T) :
    H.idempotent hμ S ≫ H.idempotent hμ T = 0 := by
  rw [HeckeTower.idempotent, HeckeTower.idempotent, ← H.hom_mul,
    matrixUnit_mul_of_ne hq hμ _ _ h.symm, map_zero]

/-- There is nothing between the path idempotents of two tableaux of different shapes. -/
theorem idempotent_comp_comp_of_ne (hν : ν.card = m) (h : μ ≠ ν) (S : StandardYoungTableau μ)
    (T : StandardYoungTableau ν) (f : tensorPow X m ⟶ tensorPow X m) :
    H.idempotent hμ S ≫ f ≫ H.idempotent hν T = 0 := by
  obtain ⟨x, rfl⟩ := H.surjective m f
  rw [HeckeTower.idempotent, HeckeTower.idempotent, ← H.hom_mul, ← H.hom_mul,
    ← pathIdempotent_cellSeq hq hμ, ← pathIdempotent_cellSeq hq hν,
    pathIdempotent_mul_mul_of_shape_ne hq (by
      rw [Tableau.shape_cellSeq, Tableau.shape_cellSeq]
      exact h.symm), map_zero]

/-- The path idempotents of two tableaux of the same shape are equivalent. -/
theorem idempotent_equivalent (S T : StandardYoungTableau μ) :
    ∃ a b : tensorPow X m ⟶ tensorPow X m,
      a ≫ b = H.idempotent hμ S ∧ b ≫ a = H.idempotent hμ T :=
  ⟨H.hom m (matrixUnit hq.isUnit hμ T S), H.hom m (matrixUnit hq.isUnit hμ S T), by
    rw [← H.hom_mul, matrixUnit_mul_matrixUnit hq, HeckeTower.idempotent], by
    rw [← H.hom_mul, matrixUnit_mul_matrixUnit hq, HeckeTower.idempotent]⟩

/-- The path idempotents are minimal. -/
theorem idempotent_minimal (T : StandardYoungTableau μ) (f : tensorPow X m ⟶ tensorPow X m) :
    ∃ c : k, H.idempotent hμ T ≫ f ≫ H.idempotent hμ T = c • H.idempotent hμ T := by
  obtain ⟨x, rfl⟩ := H.surjective m f
  refine ⟨seminormalRep hq hμ x (Finsupp.single T 1) T, ?_⟩
  rw [HeckeTower.idempotent, ← H.hom_mul, ← H.hom_mul, HeckeMatrixUnitSanity.minimal hq, map_smul]

include H in
/-- The path idempotents of all tableaux with `m` cells add up to the identity. -/
theorem sum_idempotent [Fintype {μ : YoungDiagram // μ.card = m}]
    [∀ μ : YoungDiagram, Fintype (StandardYoungTableau μ)] :
    ∑ μ : {μ : YoungDiagram // μ.card = m}, ∑ T : StandardYoungTableau μ.1, H.idempotent μ.2 T =
      𝟙 (tensorPow X m) := by
  simp only [HeckeTower.idempotent, ← map_sum, sum_matrixUnit_self hq, map_one]
  rfl

/-- **The branching rule.** With one more factor on the right, a path idempotent fixes the ones of
the tableaux that prolong its tableau and annihilates the others. -/
theorem idempotent_comp_whiskerRight (T : StandardYoungTableau μ) (hν : ν.card = m + 1)
    (U : StandardYoungTableau ν) : H.idempotent hν U ≫
        (tensorPowShift X m).inv ≫ H.idempotent hμ T ▷ X ≫ (tensorPowShift X m).hom =
      if ∀ c ∈ μ, U.entry c.1 c.2 = T.entry c.1 c.2 then H.idempotent hν U else 0 := by
  have h := congrArg (H.hom (m + 1)) (HeckeMatrixUnitSanity.branching hq hμ T hν U)
  rw [H.hom_mul, H.hom_incl, apply_ite (H.hom (m + 1)), map_zero] at h
  exact h

/-- The path idempotent of the column with two cells is the idempotent of `X ⊗ X` that defines the
tower. -/
theorem idempotent_column_two (h2 : μ.card = 2) (h : (1, 0) ∈ μ) (T : StandardYoungTableau μ) :
    H.idempotent h2 T = X ◁ (ρ_ X).hom ≫ H.proj ≫ X ◁ (ρ_ X).inv := by
  have key : ∀ {P : C} (e : P ≅ X ⊗ X), (1 + q)⁻¹ • (q • 𝟙 P - e.hom ≫ H.op.hom ≫ e.inv) =
      e.hom ≫ H.proj ≫ e.inv := by
    intro P e
    have h1 := inv_mul_cancel₀ hq.one_add_ne_zero
    simp only [projectionIso_hom, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
    linear_combination (norm := module) h1 • (e.hom ≫ H.proj ≫ e.inv)
  refine Eq.trans ?_ (key (whiskerLeftIso X (ρ_ X)))
  rw [HeckeTower.idempotent, HeckeMatrixUnitSanity.two_cells_column hq h2 h, map_smul, map_sub,
    map_smul, map_one, H.hom_two]
  rfl

end PathIdempotents

section Objects

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {q : k} {hq : IsGeneric q}
  {n : ℕ} {X : C} (H : HeckeTower hq n X) [IsIdempotentComplete C] {μ ν : YoungDiagram}

/-- The object of a Young diagram is zero exactly when the diagram has more than `n` rows. -/
theorem isZero_obj_iff : IsZero (H.obj μ) ↔ n < μ.colLen 0 :=
  H.isZero_obj_iff

/-- Every standard tableau of shape `μ` and every splitting of its path idempotent gives the same
object. -/
theorem obj_iso {m : ℕ} (hμ : μ.card = m) (T : StandardYoungTableau μ) {Y : C}
    (s : Retract Y (tensorPow X m)) (hs : s.r ≫ s.i = H.hom m (matrixUnit hq.isUnit hμ T T)) :
    Nonempty (H.obj μ ≅ Y) :=
  H.nonempty_obj_iso hμ T s hs

/-- The endomorphisms of the object of a Young diagram are scalars. -/
theorem obj_end_scalar (f : H.obj μ ⟶ H.obj μ) : ∃ c : k, f = c • 𝟙 (H.obj μ) :=
  H.exists_obj_eq_smul_id f

/-- The objects of two Young diagrams with the same number of cells and at most `n` rows are
isomorphic only if the diagrams are equal. -/
theorem obj_iso_iff (h : μ.card = ν.card) (hμ : μ.colLen 0 ≤ n) :
    Nonempty (H.obj μ ≅ H.obj ν) ↔ μ = ν := by
  constructor
  · rintro ⟨e⟩
    by_contra hne
    refine not_lt.2 hμ (H.isZero_obj_iff.1 ((IsZero.iff_id_eq_zero _).2 ?_))
    rw [← e.hom_inv_id, H.eq_zero_of_ne hne h e.hom, zero_comp]
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- The object of the empty diagram is the unit object. -/
theorem obj_bot_iso : Nonempty (H.obj ⊥ ≅ 𝟙_ C) :=
  H.nonempty_obj_bot_iso

/-- The object of the diagram with one cell is `X`. -/
theorem obj_cell_iso (hμ : μ.card = 1) : Nonempty (H.obj μ ≅ X) :=
  H.nonempty_obj_cell_iso hμ

/-- On the object of a row all generators act as `q`. -/
theorem obj_row (h : μ.colLen 0 ≤ 1) (i : Fin (μ.card - 1)) :
    (H.retract μ).i ≫ H.hom μ.card (HeckeAlgebraB.T (q - 1) q i) = q • (H.retract μ).i :=
  H.retract_i_comp_hom_T_of_row h i

/-- On the object of a column all generators act as `-1`. -/
theorem obj_column (h : μ.rowLen 0 ≤ 1) (i : Fin (μ.card - 1)) :
    (H.retract μ).i ≫ H.hom μ.card (HeckeAlgebraB.T (q - 1) q i) = -(H.retract μ).i :=
  H.retract_i_comp_hom_T_of_column h i

/-- **The Pieri rule.** The product of the object of a diagram with `X` is the direct sum of the
objects of the diagrams with at most `n` rows that have one cell more. -/
theorem obj_tensor_iso [HasFiniteBiproducts C]
    (μ : YoungGraph n) :
    Nonempty (H.obj μ.diagram ⊗ X ≅ ⨁ fun e : Quiver.Star μ => H.obj e.1.diagram) :=
  H.nonempty_obj_tensor_iso μ

end Objects

section Examples

variable {k : Type u} [Field k]

/-- The vector comodule of quantum `SL(n)` has a Hecke tower with at most `n` rows, in which Jimbo's
R-matrix gives the action of the generators. -/
theorem vector_tower (q : kˣ) (hq : IsGeneric ((q : k) ^ 2)) (n : ℕ) :
    ∃ H : HeckeTower hq n (vectorComodule q n),
      H.op = OqSL.heckeOperator q n ∧ H.hom = OqSL.heckeAction q n :=
  ⟨.ofHom (OqSL.heckeOperator q n) (OqSL.heckeAction q n) (OqSL.heckeAction_T q n)
    (OqSL.heckeAction_surjective hq) (OqSL.heckeAction_eq_zero_iff hq),
    HeckeTower.op_ofHom _ _ _, HeckeTower.hom_ofHom _ _ _⟩

/-- The kernels are those of the action on the tensor powers of the vector comodule of quantum
`SL(n)`, as in the source. -/
theorem kernel_eq {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {q : kˣ} {hq : IsGeneric ((q : k) ^ 2)} {n : ℕ}
    {X : C} (H : HeckeTower hq n X) (m : ℕ)
    (x : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    H.hom m x = 0 ↔ OqSL.heckeAction q n m x = 0 :=
  (H.hom_eq_zero_iff m x).trans (OqSL.heckeAction_eq_zero_iff hq m x).symm

/-- The vector comodule of quantum `SL(n)` has no Hecke tower with another number of rows. -/
theorem vector_rows {q : kˣ} (hq : IsGeneric ((q : k) ^ 2)) {n n' : ℕ} {q' : k}
    {hq' : IsGeneric q'} (H : HeckeTower hq' n' (vectorComodule q n)) : n' = n :=
  H.rows_unique (vector_tower q hq n).choose

section OneRow

variable {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {q : k}

/-- With at most one row the automorphism of `X ⊗ X` is the scalar `q`. -/
theorem op_one_row {hq : IsGeneric q} {X : C} (H : HeckeTower hq 1 X) :
    H.op.hom = q • 𝟙 (X ⊗ X) :=
  H.op_eq_smul

/-- With at most one row the idempotent of `X ⊗ X`, which belongs to the column with two cells, is
zero. -/
theorem proj_one_row {hq : IsGeneric q} {X : C} (H : HeckeTower hq 1 X) : H.proj = 0 := by
  have h : (q + 1) • H.proj = 0 := sub_eq_self.1 H.op_eq_smul
  exact (smul_eq_zero.1 h).resolve_left ((add_comm q 1).trans_ne hq.one_add_ne_zero)

variable (hq : IsGeneric q)

/-- The objects with a Hecke tower with at most one row are those all of whose tensor powers are not
zero and have only scalar endomorphisms. -/
theorem one_row_iff {X : C} : Nonempty (HeckeTower hq 1 X) ↔ ∀ m, 𝟙 (tensorPow X m) ≠ 0 ∧
    ∀ f : tensorPow X m ⟶ tensorPow X m, ∃ c : k, f = c • 𝟙 (tensorPow X m) :=
  HeckeTower.nonempty_one_iff hq

end OneRow

/-- The line, as a vector space, has a Hecke tower with at most one row. -/
theorem line_tower {q : k} (hq : IsGeneric q) : Nonempty (HeckeTower hq 1 (𝟙_ (ModuleCat k))) :=
  (one_row_iff hq).2 fun m => ⟨id_tensorPow_line_ne_zero m, exists_tensorPow_line_eq_smul m⟩

/-- The plane, as a vector space with the usual tensor product, has no Hecke tower. -/
theorem plane_no_tower {q : k} (hq : IsGeneric q) (n : ℕ) :
    IsEmpty (HeckeTower hq n (ModuleCat.of k (k × k))) := by
  refine ⟨fun H => ?_⟩
  obtain ⟨f, hf⟩ := exists_plane_ne_smul k
  obtain ⟨c, hc⟩ := H.exists_eq_smul_id f
  exact hf c hc

end Examples

end HeckeTowerSanity

end Published5.KazhdanWenzl
