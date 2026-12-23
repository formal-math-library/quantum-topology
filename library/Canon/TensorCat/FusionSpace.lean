import Canon.Lemmas.TensorCat.EndScalar
import Canon.TensorCat.Component
import Canon.TensorCat.Simples
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Retract

/-!
# The fusion spaces of a semisimple multitensor category

Let `C` be a semisimple multitensor category over a field `k`, with a simple object `X_i` chosen
in each isomorphism class `i` of simple objects.  The fusion space `H^l_{ij}` is the vector
space of the morphisms from `X_l` to `X_i ⊗ X_j`; its dimension is the multiplicity of `X_l` in
`X_i ⊗ X_j`, so that `X_i ⊗ X_j` is the direct sum of the objects `H^l_{ij} ⊗ X_l`.  When `X_i`
and `X_j` are direct summands `1_i` and `1_j` of the unit object and `X_p` lies in the component
`C_{ij} = 1_i ⊗ C ⊗ 1_j`, the unit constraints identify `H^p_{pj}` and `H^p_{ip}` with the
endomorphisms of `X_p`, which are the scalars by Schur's lemma, the field `k` being algebraically
closed.

## Main definitions

* `TensorCat.fusionSpace k C i j l`: the fusion space `H^l_{ij} = Hom(X_l, X_i ⊗ X_j)`, a vector
  space over `k`.
* `TensorCat.fusionSpaces k C`: the fusion spaces together with the identifications of
  `H^p_{pj}` and `H^p_{ip}` with `k` by the unit constraints.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The fusion space `H^l_{ij}` of a `k`-linear monoidal category `C`, for three isomorphism
classes `i`, `j`, `l` of simple objects: with a simple object `X_i` fixed in each class `i`, it
is the `k`-vector space `Hom(X_l, X_i ⊗ X_j)` of the morphisms from `X_l` to the tensor product
of `X_i` and `X_j`.

Convention: the source's identifications of `H^p_{pj}` and `H^p_{ip}` with `k` by the unit constraints are not data of this space: they are the second component of `TensorCat.fusionSpaces`. `X_i` is the chosen representative `i.out` of the class `i`; another choice gives an isomorphic space.

See more: egno-tensor-categories p.94 -/
noncomputable def fusionSpace (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (i j l : SimpleClass C) : ModuleCat.{v} k :=
  ModuleCat.of k (l.out ⟶ i.out ⊗ j.out)

/-- The fusion spaces `H^l_{ij}` of a `k`-linear monoidal category `C`, with their
identifications by the unit constraints: a pair `(H, U)`. Let `X_i` be the simple object chosen
in the isomorphism class `i`.

* `H i j l` is the fusion space `H^l_{ij} = Hom(X_l, X_i ⊗ X_j)`, a vector space over `k`.
* Let `k` be algebraically closed and `C` a multitensor category over `k`. Let `X_i` and `X_j`
  be direct summands of the unit object, `X_i` by morphisms `ι_i : X_i ⟶ 1` and `π_i : 1 ⟶ X_i`
  with `ι_i ≫ π_i = 1`, and `X_j` by `ι_j` and `π_j`. Let `X_p` lie in the component subcategory
  `C_{ij}` of the idempotents `π_i ≫ ι_i` and `π_j ≫ ι_j` of the unit object. Then `U` gives two
  linear isomorphisms. The first identifies `H^p_{pj}` with `k`: it sends `f` to the scalar `c`
  such that `f ≫ (X_p ⊗ ι_j) ≫ ρ` is `c` times the identity of `X_p`, where
  `ρ : X_p ⊗ 1 ⟶ X_p` is the right unit constraint; the scalar `1` comes from
  `ρ⁻¹ ≫ (X_p ⊗ π_j)`. The second identifies `H^p_{ip}` with `k`: it sends `f` to the scalar of
  `f ≫ (ι_i ⊗ X_p) ≫ λ`, where `λ : 1 ⊗ X_p ⟶ X_p` is the left unit constraint; the scalar `1`
  comes from `λ⁻¹ ≫ (π_i ⊗ X_p)`.

Convention: `X_i` is the representative `i.out`. The source's `X_i`, `i ∈ I₀`, is the summand `1_i` of the unit object; here its inclusion and projection are given, and rescaling the inclusion rescales the identification. The endomorphisms of `X_p` are the scalars by Schur's lemma: `k` is algebraically closed and the morphism spaces of a multitensor category are finite dimensional.

The spaces `H` are defined for every `k`-linear monoidal category. The identifications `U` are
given in the setting of the source, an algebraically closed field and a multitensor category;
that the category is semisimple is not asked.

See more: egno-tensor-categories p.94
See more: egno-tensor-categories p.93
See more: egno-tensor-categories p.94 -/
noncomputable def fusionSpaces (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] :
    Σ H : SimpleClass C → SimpleClass C → SimpleClass C → ModuleCat.{v} k,
      ∀ (p i j : SimpleClass C) (ri : Retract i.out (𝟙_ C)) (rj : Retract j.out (𝟙_ C)),
        componentSubcategory (ri.r ≫ ri.i) (rj.r ≫ rj.i) p.out →
        ∀ [IsAlgClosed k] [IsMultitensor k C], (H p j p ≃ₗ[k] k) × (H i p p ≃ₗ[k] k) :=
  ⟨fun i j l => ModuleCat.of k (l.out ⟶ i.out ⊗ j.out), fun p i j ri rj hp =>
    (LinearEquiv.trans
      (show (p.out ⟶ p.out ⊗ j.out) ≃ₗ[k] End p.out from
        { toFun := fun f => f ≫ p.out ◁ rj.i ≫ (ρ_ p.out).hom
          map_add' := fun f g => Preadditive.add_comp _ _ _ f g _
          map_smul' := fun c f => Linear.smul_comp _ _ _ c f _
          invFun := fun g => g ≫ (ρ_ p.out).inv ≫ p.out ◁ rj.r
          left_inv := fun f => by
            simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
              rj.retract, MonoidalCategory.whiskerLeft_id, Category.comp_id]
          right_inv := fun g => by
            simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hp.2,
              Category.id_comp, Iso.inv_hom_id, Category.comp_id] })
      (LinearEquiv.ofBijective (Algebra.linearMap k (End p.out))
        (IsLocallyFinite.bijective_algebraMap_end k p.out)).symm,
    LinearEquiv.trans
      (show (p.out ⟶ i.out ⊗ p.out) ≃ₗ[k] End p.out from
        { toFun := fun f => f ≫ ri.i ▷ p.out ≫ (λ_ p.out).hom
          map_add' := fun f g => Preadditive.add_comp _ _ _ f g _
          map_smul' := fun c f => Linear.smul_comp _ _ _ c f _
          invFun := fun g => g ≫ (λ_ p.out).inv ≫ ri.r ▷ p.out
          left_inv := fun f => by
            simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight,
              ri.retract, MonoidalCategory.id_whiskerRight, Category.comp_id]
          right_inv := fun g => by
            simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hp.1,
              Category.id_comp, Iso.inv_hom_id, Category.comp_id] })
      (LinearEquiv.ofBijective (Algebra.linearMap k (End p.out))
        (IsLocallyFinite.bijective_algebraMap_end k p.out)).symm)⟩

end TensorCat
