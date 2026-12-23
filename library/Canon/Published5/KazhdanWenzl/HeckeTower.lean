/-
Hecke algebras acting on the tensor powers of an object of a linear monoidal category.
-/
import Canon.Lemmas.Published5.MatrixUnit
import Canon.Lemmas.Published5.PairOperators
import Canon.Published5.SeminormalRep
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Hecke towers

Let `X` be an object of a `k`-linear monoidal category and `q` a generic parameter. An idempotent
`a` of `X ⊗ X` with a cubic relation on `X ⊗ X ⊗ X` makes the Hecke algebras `H_m(q)` of type `A`
act on the tensor powers `X^{⊗m}`. In a category with the fusion rules of `SL(n)` they map onto the
endomorphism algebras of the tensor powers, and the kernels are known: the simple factors of
`H_m(q)` that survive are those of the Young diagrams with at most `n` rows. This file defines such
towers, and the summands of the tensor powers that they give.

## Main definitions

* `Published5.KazhdanWenzl.HeckeTower hq n X`: an idempotent of `X ⊗ X` for which the Hecke algebras
  map onto the endomorphism algebras of the tensor powers, with the kernels for `n` rows.
* `Published5.KazhdanWenzl.HeckeTower.hom`: the homomorphisms `H_m(q) → End (X^{⊗m})`.
* `Published5.KazhdanWenzl.HeckeTower.obj`: the object of a Young diagram.
-/

namespace Published5.KazhdanWenzl

open CategoryTheory Limits MonoidalCategory BraidRep HeckeAlgebraB.Seminormal Pair

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {q : k} {X : C}

/-- The automorphism `q - (q + 1) a` of `X ⊗ X` for an idempotent `a`: it acts as `-1` on the image
of `a` and as `q` on the image of `1 - a`. -/
@[simps]
def projectionIso (hq : IsGeneric q) (a : X ⊗ X ⟶ X ⊗ X) (ha : a ≫ a = a) : X ⊗ X ≅ X ⊗ X where
  hom := q • 𝟙 (X ⊗ X) - (q + 1) • a
  inv := q⁻¹ • (𝟙 (X ⊗ X) - (q + 1) • a)
  hom_inv_id := by
    have h : q⁻¹ * q = 1 := inv_mul_cancel₀ hq.1
    simp only [Preadditive.sub_comp, Linear.comp_smul, Preadditive.comp_sub, Linear.smul_comp,
      Category.id_comp, Category.comp_id, ha]
    linear_combination (norm := module) h • 𝟙 (X ⊗ X)
  inv_hom_id := by
    have h : q⁻¹ * q = 1 := inv_mul_cancel₀ hq.1
    simp only [Preadditive.sub_comp, Linear.comp_smul, Preadditive.comp_sub, Linear.smul_comp,
      Category.id_comp, Category.comp_id, ha]
    linear_combination (norm := module) h • 𝟙 (X ⊗ X)

/-- The quadratic relation of the automorphism `q - (q + 1) a`. -/
theorem projectionIso_quadratic (hq : IsGeneric q) (a : X ⊗ X ⟶ X ⊗ X) (ha : a ≫ a = a) :
    (projectionIso hq a ha).hom ≫ (projectionIso hq a ha).hom =
      (q - 1) • (projectionIso hq a ha).hom + q • 𝟙 (X ⊗ X) := by
  simp only [projectionIso_hom, Preadditive.sub_comp, Linear.comp_smul, Preadditive.comp_sub,
    Linear.smul_comp, Category.id_comp, Category.comp_id, ha]
  module

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The braid relation of the automorphism `q - (q + 1) a` in terms of the idempotent `a`. -/
theorem projectionIso_braid_iff (hq : IsGeneric q) (a : X ⊗ X ⟶ X ⊗ X) (ha : a ≫ a = a) :
    firstTwo (projectionIso hq a ha).hom ≫ X ◁ (projectionIso hq a ha).hom ≫
          firstTwo (projectionIso hq a ha).hom =
        X ◁ (projectionIso hq a ha).hom ≫ firstTwo (projectionIso hq a ha).hom ≫
          X ◁ (projectionIso hq a ha).hom ↔
      firstTwo a ≫ X ◁ a ≫ firstTwo a - (q / (1 + q) ^ 2) • firstTwo a =
        X ◁ a ≫ firstTwo a ≫ X ◁ a - (q / (1 + q) ^ 2) • X ◁ a := by
  have h1 : firstTwo a ≫ firstTwo a = firstTwo a := by
    rw [firstTwo, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      ha]
  have h2 : X ◁ a ≫ X ◁ a = X ◁ a := by rw [← MonoidalCategory.whiskerLeft_comp, ha]
  have h3 : firstTwo (projectionIso hq a ha).hom =
      q • 𝟙 (X ⊗ (X ⊗ X)) - (q + 1) • firstTwo a := by
    simp [firstTwo, sub_eq_add_neg, ← neg_smul]
  have h4 : X ◁ (projectionIso hq a ha).hom = q • 𝟙 (X ⊗ (X ⊗ X)) - (q + 1) • X ◁ a := by
    simp [sub_eq_add_neg, ← neg_smul]
  have h5 := braid_iff_of_idem (A := End (X ⊗ (X ⊗ X))) hq.one_add_ne_zero (a := firstTwo a)
    (b := X ◁ a) h1 h2
  rw [h3, h4]
  simpa only [End.mul_def, End.one_def, Category.assoc] using h5

/-- The action of the Hecke algebra `H_m(q)` on the tensor power `X^{⊗m}` that an idempotent `a` of
`X ⊗ X` defines: the generator `T_i` acts as `q - (q + 1) a` on the factors `i` and `i + 1`. -/
noncomputable def heckeRep (hq : IsGeneric q) (a : X ⊗ X ⟶ X ⊗ X) (ha : a ≫ a = a)
    (h : firstTwo a ≫ X ◁ a ≫ firstTwo a - (q / (1 + q) ^ 2) • firstTwo a =
      X ◁ a ≫ firstTwo a ≫ X ◁ a - (q / (1 + q) ^ 2) • X ◁ a) :
    (m : ℕ) → HeckeAlgebraB k (q - 1) q m →ₐ[k] End (tensorPow X m)
  | 0 => HeckeAlgebraB.lift _ _ (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      fun i => i.elim0
  | m + 1 => HeckeAlgebraB.lift _ _ (fun i : Fin m => (atPair (projectionIso hq a ha) m i).hom)
      (fun i => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact atPair_quadratic _ _ _ (projectionIso_quadratic hq a ha) m i)
      (fun i j hij => atPair_braid _ (first_braid _ ((projectionIso_braid_iff hq a ha).2 h)) m i j
        hij.symm)
      fun i j hij => (atPair_comm _ m i j hij).symm

/-- A generator acts by the automorphism `q - (q + 1) a` on two neighbouring factors. -/
theorem heckeRep_T (hq : IsGeneric q) (a : X ⊗ X ⟶ X ⊗ X) (ha : a ≫ a = a)
    (h : firstTwo a ≫ X ◁ a ≫ firstTwo a - (q / (1 + q) ^ 2) • firstTwo a =
      X ◁ a ≫ firstTwo a ≫ X ◁ a - (q / (1 + q) ^ 2) • X ◁ a) (m : ℕ) (i : Fin m) :
    heckeRep hq a ha h (m + 1) (HeckeAlgebraB.T (q - 1) q (n := m + 1) i) =
      (atPair (projectionIso hq a ha) m i).hom := by
  rw [heckeRep]
  exact HeckeAlgebraB.lift_T _ _ _ _ _ _ _

/-- A **Hecke tower** with at most `n` rows on an object `X` of a `k`-linear monoidal category, for
a generic parameter `q`: an idempotent `a` of `X ⊗ X` such that, with `a ⊗ 1` and `1 ⊗ a` on
`X ⊗ X ⊗ X` and `c = q / (1 + q)²`,
`(a ⊗ 1) (1 ⊗ a) (a ⊗ 1) - c (a ⊗ 1) = (1 ⊗ a) (a ⊗ 1) (1 ⊗ a) - c (1 ⊗ a)`.
Then the Hecke algebras `H_m(q)` act on the tensor powers `X^{⊗m}`. They map onto the endomorphisms
of `X^{⊗m}`, and an element of `H_m(q)` is in the kernel exactly when it acts as zero on the
seminormal representations of all Young diagrams with `m` cells and at most `n` rows.

See more: jordans-sl-n-type p.19
See more: jordans-sl-n-type p.17
See more: jordans-sl-n-type p.18
See more: crampe-d-andecy-fused-braids-centralisers p.32
Convention: requirements (i)–(iii) of the cited assumption and no more, on purpose: `HeckeDatum` extends this by the other three; a monoidal category over any field, not only a strict C*-tensor category over `ℂ`; `q` is any element at which no quantum integer vanishes, the source's is real; tensor powers are bracketed to the right and end in the unit object; `n = 0` and `n = 1` are allowed. -/
structure HeckeTower {q : k} (hq : IsGeneric q) (n : ℕ) (X : C) where
  /-- The idempotent of `X ⊗ X`. -/
  proj : X ⊗ X ⟶ X ⊗ X
  /-- The morphism `proj` is an idempotent. -/
  proj_comp_proj : proj ≫ proj = proj
  /-- The relation of the idempotent on the first two and on the last two factors. -/
  proj_relation : firstTwo proj ≫ X ◁ proj ≫ firstTwo proj - (q / (1 + q) ^ 2) • firstTwo proj =
    X ◁ proj ≫ firstTwo proj ≫ X ◁ proj - (q / (1 + q) ^ 2) • X ◁ proj
  /-- Every endomorphism of a tensor power comes from the Hecke algebra. -/
  surjective (m : ℕ) : Function.Surjective (heckeRep hq proj proj_comp_proj proj_relation m)
  /-- The elements that act as zero on the tensor power are those that act as zero on the
  seminormal representations of the Young diagrams with at most `n` rows. -/
  hom_eq_zero_iff (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m) :
    heckeRep hq proj proj_comp_proj proj_relation m x = 0 ↔
      ∀ (μ : YoungDiagram) (hμ : μ.card = m), μ.colLen 0 ≤ n → seminormalRep hq hμ x = 0

namespace HeckeTower

variable {hq : IsGeneric q} {n : ℕ} (H : HeckeTower hq n X)

/-- The automorphism of `X ⊗ X` by which the generators of the Hecke algebras act. -/
abbrev op : X ⊗ X ≅ X ⊗ X := projectionIso hq H.proj H.proj_comp_proj

/-- The action of the Hecke algebra on `m` strands on the `m`-th tensor power of `X`. -/
noncomputable abbrev hom (m : ℕ) : HeckeAlgebraB k (q - 1) q m →ₐ[k] End (tensorPow X m) :=
  heckeRep hq H.proj H.proj_comp_proj H.proj_relation m

/-- A generator acts by the automorphism `op` on two neighbouring factors. -/
theorem hom_T (m : ℕ) (i : Fin m) :
    H.hom (m + 1) (HeckeAlgebraB.T (q - 1) q (n := m + 1) i) = (atPair H.op m i).hom :=
  heckeRep_T hq _ _ _ m i

/-- The path idempotent of a standard tableau `T` with `m` cells, acting on the tensor power
`X^{⊗m}`: the image of the element `matrixUnit T T` of the Hecke algebra `H_m(q)`. It is zero if `T`
has more than `n` rows; the others are minimal idempotents, pairwise orthogonal, and their sum is
`1`. -/
noncomputable def idempotent {m : ℕ} {μ : YoungDiagram} (hμ : μ.card = m)
    (T : StandardYoungTableau μ) : tensorPow X m ⟶ tensorPow X m :=
  H.hom m (matrixUnit hq.isUnit hμ T T)

/-- A path idempotent is an idempotent. -/
theorem idempotent_comp_self {m : ℕ} {μ : YoungDiagram} (hμ : μ.card = m)
    (T : StandardYoungTableau μ) : H.idempotent hμ T ≫ H.idempotent hμ T = H.idempotent hμ T := by
  rw [idempotent, ← End.mul_def, ← map_mul, matrixUnit_mul_matrixUnit hq]

variable (μ : YoungDiagram)

/-- The path idempotent of the row reading tableau of a Young diagram. -/
noncomputable def rowIdempotent : tensorPow X μ.card ⟶ tensorPow X μ.card :=
  H.idempotent rfl μ.rowReadingTableau

/-- The path idempotent of the row reading tableau is an idempotent. -/
theorem rowIdempotent_comp_self : H.rowIdempotent μ ≫ H.rowIdempotent μ = H.rowIdempotent μ :=
  H.idempotent_comp_self _ _

variable [IsIdempotentComplete C]

/-- The path idempotent of the row reading tableau has an image. -/
instance hasEqualizer_rowIdempotent : HasEqualizer (𝟙 (tensorPow X μ.card)) (H.rowIdempotent μ) :=
  (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent C).1 inferInstance _ _
    (H.rowIdempotent_comp_self μ)

/-- The image of the path idempotent is a retract of the tensor power. -/
theorem equalizer_ι_comp_lift :
    equalizer.ι (𝟙 _) (H.rowIdempotent μ) ≫ equalizer.lift (H.rowIdempotent μ)
      ((Category.comp_id _).trans (H.rowIdempotent_comp_self μ).symm) = 𝟙 _ := by
  ext
  simp [← equalizer.condition]

/-- The **object of a Young diagram** `μ` in a Hecke tower: the image of the path idempotent of the
row reading tableau of `μ` in the tensor power of `X` with as many factors as `μ` has cells. For a
diagram with more than `n` rows it is a zero object.

See more: tuba-wenzl-braided p.26
See more: blanchet-hecke-algebras-modular p.8
Convention: the category is idempotent complete, and the image of an idempotent is its equalizer with the identity; every other standard tableau of shape `μ` gives an isomorphic object. -/
noncomputable def obj : C := equalizer (𝟙 (tensorPow X μ.card)) (H.rowIdempotent μ)

/-- The object of a Young diagram as a retract of the tensor power. -/
noncomputable def retract : Retract (H.obj μ) (tensorPow X μ.card) where
  i := equalizer.ι (𝟙 _) (H.rowIdempotent μ)
  r := equalizer.lift (H.rowIdempotent μ)
    ((Category.comp_id _).trans (H.rowIdempotent_comp_self μ).symm)
  retract := H.equalizer_ι_comp_lift μ

/-- The projection onto the object of a Young diagram followed by the inclusion is the path
idempotent of the row reading tableau. -/
theorem retract_r_comp_i : (H.retract μ).r ≫ (H.retract μ).i =
    H.hom μ.card (matrixUnit hq.isUnit rfl μ.rowReadingTableau μ.rowReadingTableau) :=
  equalizer.lift_ι _ _

end HeckeTower

end Published5.KazhdanWenzl
