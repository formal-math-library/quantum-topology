import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Canon.CategoryTheory.Monoidal.Fusion.RepFiniteGroup

/-!
# The fusion theory `Rep(G)` of a finite group

For a finite group `G` and an algebraically closed field `k` of characteristic zero, the
irreducible representations of `G` give a fusion theory in Kitaev's sense: the labels are the
isomorphism classes of irreducible representations, the fusion space of three labels is the
space of intertwiners `c ⟶ a ⊗ b` between chosen representatives, the associativity data are the
6j-symbols and the braiding is the flip of the two tensor factors.

The 6j-symbols are written without bases.  A tree that splits `d` into `e c` and then `e` into
`a b` is a vector of `Hom(d, e ⊗ c) ⊗ Hom(e, a ⊗ b)`, and composition sends it to an intertwiner
`d ⟶ (a ⊗ b) ⊗ c`.  By complete reducibility and Schur's lemma the sum of these maps over the
labels `e` is a linear isomorphism onto `Hom(d, (a ⊗ b) ⊗ c)` (`RepFusion.bijective_treeMap`),
and likewise for the trees that split `d` into `a f` and then `f` into `b c`.  The F-move is the
associativity isomorphism of `Rep(G)` read through these two isomorphisms.

## Main definitions

* `RepFusion.fusionTheory rep h`: the fusion theory `Rep(G)` for a labelling `rep` of the
  irreducible representations: its fusion spaces, F-moves and braiding.
* `RepFusion.fusionTheory.IsLabelling rep`: the family `rep` has one member in each isomorphism
  class of irreducible representations.
* `RepFusion.treeMap`: the composition map out of a space of trees.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct DirectSum

namespace RepFusion

section Tree

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D] {M : Type*} [DecidableEq M]

/-- The composition map out of a space of trees.  For a `k`-linear functor `T : C ⥤ D`, a family
`rep` of objects of `C`, an object `Y` of `C` and an object `d` of `D`, it is the linear map from
the direct sum over the indices `f` of `Hom(d, T (rep f)) ⊗ Hom(rep f, Y)` to `Hom(d, T Y)` that
sends `χ ⊗ ω` in the summand of `f` to the composite `χ ≫ T ω`. -/
noncomputable def treeMap (T : C ⥤ D) [T.Additive] [T.Linear k] (rep : M → C) (Y : C) (d : D) :
    (⨁ f, (d ⟶ T.obj (rep f)) ⊗[k] (rep f ⟶ Y)) →ₗ[k] (d ⟶ T.obj Y) :=
  DirectSum.toModule k M (d ⟶ T.obj Y) fun f =>
    TensorProduct.lift (LinearMap.mk₂ k (fun (χ : d ⟶ T.obj (rep f)) (ω : rep f ⟶ Y) => χ ≫ T.map ω)
      (fun χ χ' ω => Preadditive.add_comp _ _ _ χ χ' (T.map ω))
      (fun c χ ω => Linear.smul_comp _ _ _ c χ (T.map ω))
      (fun χ ω ω' => by rw [T.map_add, Preadditive.comp_add])
      (fun c χ ω => by rw [T.map_smul, Linear.comp_smul]))

/-- The composition map on a tree `χ ⊗ ω` in the summand of `f` is the composite `χ ≫ T ω`. -/
theorem treeMap_lof_tmul (T : C ⥤ D) [T.Additive] [T.Linear k] (rep : M → C) (Y : C) (d : D)
    (f : M) (χ : d ⟶ T.obj (rep f)) (ω : rep f ⟶ Y) :
    treeMap (k := k) T rep Y d
      (DirectSum.lof k M (fun f => (d ⟶ T.obj (rep f)) ⊗[k] (rep f ⟶ Y)) f (χ ⊗ₜ[k] ω)) =
        χ ≫ T.map ω := by
  rw [treeMap, DirectSum.toModule_lof, TensorProduct.lift.tmul]
  rfl

/-- The composition map out of a space of trees is bijective when the family `rep` satisfies
Schur's lemma (no nonzero morphism between two distinct members, and every endomorphism of a
member is a scalar) and `Y` is a finite direct sum of members of the family. -/
theorem bijective_treeMap (T : C ⥤ D) [T.Additive] [T.Linear k] (rep : M → C) (Y : C) (d : D)
    (hzero : ∀ f f' : M, f ≠ f' → ∀ h : rep f ⟶ rep f', h = 0)
    (hscalar : ∀ (f : M) (h : rep f ⟶ rep f), ∃ c : k, h = c • 𝟙 (rep f))
    (hY : ∃ (m : ℕ) (lab : Fin m → M) (ι : ∀ i, rep (lab i) ⟶ Y) (π : ∀ i, Y ⟶ rep (lab i)),
      ∑ i, π i ≫ ι i = 𝟙 Y) :
    Function.Bijective (treeMap (k := k) T rep Y d) := by
  obtain ⟨m, lab, ι, π, hsum⟩ := hY
  let g : (d ⟶ T.obj Y) →ₗ[k] ⨁ f, (d ⟶ T.obj (rep f)) ⊗[k] (rep f ⟶ Y) :=
    ∑ i, DirectSum.lof k M (fun f => (d ⟶ T.obj (rep f)) ⊗[k] (rep f ⟶ Y)) (lab i) ∘ₗ
      (TensorProduct.mk k (d ⟶ T.obj (rep (lab i))) (rep (lab i) ⟶ Y)).flip (ι i) ∘ₗ
        Linear.rightComp k d (T.map (π i))
  have hg : ∀ x, g x = ∑ i, DirectSum.lof k M (fun f => (d ⟶ T.obj (rep f)) ⊗[k] (rep f ⟶ Y))
      (lab i) ((x ≫ T.map (π i)) ⊗ₜ[k] ι i) := fun x => by
    simp [g, LinearMap.sum_apply]
  have hright : ∀ x, treeMap (k := k) T rep Y d (g x) = x := fun x => by
    rw [hg, map_sum]
    simp only [treeMap_lof_tmul, Category.assoc, ← T.map_comp]
    rw [← Preadditive.comp_sum, ← T.map_sum, hsum, T.map_id, Category.comp_id]
  have hleft : g ∘ₗ treeMap (k := k) T rep Y d = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun f => TensorProduct.ext' fun χ ω => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, treeMap_lof_tmul, hg]
    conv_rhs => rw [← Category.comp_id ω, ← hsum, Preadditive.comp_sum, TensorProduct.tmul_sum,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : lab i = f
    · subst h
      obtain ⟨c, hc⟩ := hscalar (lab i) (ω ≫ π i)
      rw [Category.assoc, ← T.map_comp, ← Category.assoc ω, hc, T.map_smul, T.map_id,
        Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp,
        TensorProduct.smul_tmul]
    · have h0 : ω ≫ π i = 0 := hzero f (lab i) (fun h' => h h'.symm) _
      rw [Category.assoc, ← T.map_comp, ← Category.assoc ω, h0, T.map_zero, Limits.comp_zero,
        Limits.zero_comp, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨g, fun t => by simpa using congrArg (fun F => F t) hleft, hright⟩

end Tree

section Rep

open Limits

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [Group G] [Finite G]
  {M : Type*}

omit [CharZero k] [Finite G] in
/-- Schur's lemma for a family of representatives: there is no nonzero intertwiner between the
representatives of two distinct labels. -/
theorem hom_eq_zero_of_ne (rep : M → FDRep k G) (hs : ∀ a, Simple (rep a))
    (hc : ∀ X : FDRep k G, Simple X → ∃! a, Nonempty (X ≅ rep a)) (f f' : M) (hne : f ≠ f')
    (h : rep f ⟶ rep f') : h = 0 := by
  have := hs f
  have := hs f'
  have hrank := FDRep.finrank_hom_simple_simple (rep f) (rep f')
  rw [if_neg] at hrank
  · have : Subsingleton (rep f ⟶ rep f') := Module.finrank_zero_iff.mp hrank
    exact Subsingleton.elim _ _
  · rintro ⟨e⟩
    obtain ⟨a, -, huniq⟩ := hc (rep f') (hs f')
    exact hne ((huniq f ⟨e.symm⟩).trans (huniq f' ⟨Iso.refl _⟩).symm)

omit [CharZero k] [Finite G] in
/-- Schur's lemma for a representative: every endomorphism is a scalar. -/
theorem exists_eq_smul_id (rep : M → FDRep k G) (hs : ∀ a, Simple (rep a)) (f : M)
    (h : rep f ⟶ rep f) : ∃ c : k, h = c • 𝟙 (rep f) := by
  have := hs f
  have hrank := FDRep.finrank_hom_simple_simple (rep f) (rep f)
  rw [if_pos ⟨Iso.refl _⟩] at hrank
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 (rep f)) (id_nonzero (rep f))).mp hrank h
  exact ⟨c, hc.symm⟩

omit [IsAlgClosed k] in
/-- Complete reducibility in terms of a family of representatives: the identity of every object
is a finite sum of projections onto representatives followed by inclusions. -/
theorem exists_sum_comp_eq_id (rep : M → FDRep k G)
    (hc : ∀ X : FDRep k G, Simple X → ∃! a, Nonempty (X ≅ rep a)) (Y : FDRep k G) :
    ∃ (m : ℕ) (lab : Fin m → M) (ι : ∀ i, rep (lab i) ⟶ Y) (π : ∀ i, Y ⟶ rep (lab i)),
      ∑ i, π i ≫ ι i = 𝟙 Y := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨m, S, hS, ⟨e⟩⟩ := exists_iso_biproduct_simple Y
  choose lab hlab using fun i => (hc (S i) (hS i)).exists
  let ε : ∀ i, S i ≅ rep (lab i) := fun i => (hlab i).some
  refine ⟨m, lab, fun i => (ε i).inv ≫ biproduct.ι S i ≫ e.inv,
    fun i => e.hom ≫ biproduct.π S i ≫ (ε i).hom, ?_⟩
  have : ∀ i, (e.hom ≫ biproduct.π S i ≫ (ε i).hom) ≫ (ε i).inv ≫ biproduct.ι S i ≫ e.inv =
      e.hom ≫ (biproduct.π S i ≫ biproduct.ι S i) ≫ e.inv := fun i => by simp
  simp only [this]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp,
    Iso.hom_inv_id]

namespace fusionTheory

variable [DecidableEq M]

/-- The fusion space `V_c^{ab}` of three labels: the `k`-vector space of the intertwiners from
the representative of `c` to the tensor product of the representatives of `a` and `b`. -/
abbrev space (rep : M → FDRep k G) (a b c : M) : Type u :=
  rep c ⟶ rep a ⊗ rep b

/-- The family `rep` is a labelling of the irreducible representations: every `rep a` is
irreducible, and every irreducible representation is isomorphic to `rep a` for exactly one label
`a`.  So the labels stand for the isomorphism classes of irreducible representations, and `rep`
gives the chosen representative of each class. -/
def IsLabelling (rep : M → FDRep k G) : Prop :=
  (∀ a, Simple (rep a)) ∧ ∀ X : FDRep k G, Simple X → ∃! a, Nonempty (X ≅ rep a)

/-- The value of the trees that split `d` into `e c` and then `e` into `a b`: the linear map
from the direct sum over `e` of `V_d^{ec} ⊗ V_e^{ab}` to the intertwiners from `d` to
`(a ⊗ b) ⊗ c`, sending `φ ⊗ ψ` to `φ ≫ (ψ ⊗ id_c)`. -/
noncomputable def leftTree (rep : M → FDRep k G) (a b c d : M) :
    (⨁ e, space rep e c d ⊗[k] space rep a b e) →ₗ[k] (rep d ⟶ (rep a ⊗ rep b) ⊗ rep c) :=
  treeMap (tensorRight (rep c)) rep (rep a ⊗ rep b) (rep d)

/-- The value of the trees that split `d` into `a f` and then `f` into `b c`: the linear map
from the direct sum over `f` of `V_d^{af} ⊗ V_f^{bc}` to the intertwiners from `d` to
`a ⊗ (b ⊗ c)`, sending `χ ⊗ ω` to `χ ≫ (id_a ⊗ ω)`. -/
noncomputable def rightTree (rep : M → FDRep k G) (a b c d : M) :
    (⨁ f, space rep a f d ⊗[k] space rep b c f) →ₗ[k] (rep d ⟶ rep a ⊗ (rep b ⊗ rep c)) :=
  treeMap (tensorLeft (rep a)) rep (rep b ⊗ rep c) (rep d)

/-- Every intertwiner from `d` to `(a ⊗ b) ⊗ c` is the value of exactly one vector of the space of
left trees. -/
theorem bijective_leftTree (rep : M → FDRep k G) (h : IsLabelling rep) (a b c d : M) :
    Function.Bijective (leftTree rep a b c d) :=
  bijective_treeMap _ rep _ _ (hom_eq_zero_of_ne rep h.1 h.2) (exists_eq_smul_id rep h.1)
    (exists_sum_comp_eq_id rep h.2 _)

/-- Every intertwiner from `d` to `a ⊗ (b ⊗ c)` is the value of exactly one vector of the space
of right trees. -/
theorem bijective_rightTree (rep : M → FDRep k G) (h : IsLabelling rep) (a b c d : M) :
    Function.Bijective (rightTree rep a b c d) :=
  bijective_treeMap _ rep _ _ (hom_eq_zero_of_ne rep h.1 h.2) (exists_eq_smul_id rep h.1)
    (exists_sum_comp_eq_id rep h.2 _)

/-- Composition with an isomorphism `e : Y ≅ Z` of representations, as a linear isomorphism from
the intertwiners `X ⟶ Y` to the intertwiners `X ⟶ Z`. -/
noncomputable def composeIso (X : FDRep k G) {Y Z : FDRep k G} (e : Y ≅ Z) :
    (X ⟶ Y) ≃ₗ[k] (X ⟶ Z) where
  toFun g := g ≫ e.hom
  map_add' g g' := Preadditive.add_comp _ _ _ g g' e.hom
  map_smul' c g := Linear.smul_comp _ _ _ c g e.hom
  invFun g := g ≫ e.inv
  left_inv g := by simp
  right_inv g := by simp

/-- The F-move (the 6j-symbols) of four labels: the linear isomorphism from the trees that split
`d` into `e c` and then `e` into `a b` to the trees that split `d` into `a f` and then `f` into
`b c`, which carries a left tree to the right trees with the same value after the associativity
isomorphism `(a ⊗ b) ⊗ c ≅ a ⊗ (b ⊗ c)` of representations. -/
noncomputable def fMove (rep : M → FDRep k G) (h : IsLabelling rep) (a b c d : M) :
    (⨁ e, space rep e c d ⊗[k] space rep a b e) ≃ₗ[k] (⨁ f, space rep a f d ⊗[k] space rep b c f) :=
  (LinearEquiv.ofBijective (leftTree rep a b c d) (bijective_leftTree rep h a b c d)).trans
    ((composeIso (rep d) (α_ (rep a) (rep b) (rep c))).trans
      (LinearEquiv.ofBijective (rightTree rep a b c d) (bijective_rightTree rep h a b c d)).symm)

/-- The braiding move of three labels: composition with the flip `a ⊗ b ≅ b ⊗ a` of the two
tensor factors, the symmetry of the category of representations. -/
noncomputable def rMove (rep : M → FDRep k G) (a b c : M) : space rep a b c ≃ₗ[k] space rep b a c :=
  composeIso (rep c) (β_ (rep a) (rep b))

end fusionTheory

variable [DecidableEq M]

/-- The fusion theory `Rep(G)` of a finite group `G` over an algebraically closed field `k` of
characteristic zero.  Its labels are the elements of `M`, which stand for the isomorphism classes
of irreducible representations of `G` over `k`: the family `rep` gives the chosen representative
of each label, every `rep a` is irreducible and every irreducible representation is isomorphic to
`rep a` for exactly one label `a` (the hypothesis `h`).  The value has three components:

* the fusion spaces: labels `a b c` give the `k`-vector space `V_c^{ab} = Hom(c, a ⊗ b)` of the
  intertwiners from `rep c` to `rep a ⊗ rep b`;
* the F-moves, or 6j-symbols: labels `a b c d` give the linear isomorphism from the direct sum
  over `e` of `V_d^{ec} ⊗ V_e^{ab}` to the direct sum over `f` of `V_d^{af} ⊗ V_f^{bc}` that
  carries a tree `φ ⊗ ψ` to the sum of trees `χ ⊗ ω` with
  `φ ≫ (ψ ⊗ id) ≫ α = ∑ χ ≫ (id ⊗ ω)`, where `α : (a ⊗ b) ⊗ c ≅ a ⊗ (b ⊗ c)` is the
  associativity isomorphism of representations;
* the braiding: labels `a b c` give the linear isomorphism `V_c^{ab} ≃ V_c^{ba}` of composition
  with the flip `a ⊗ b ≅ b ⊗ a`.

Convention: the labels are any type `M` with a chosen family `rep` of representatives, one in each isomorphism class; the 6j-symbols are given without bases, as linear isomorphisms of tree spaces, a tree being written with its outer vertex first; the trivial braiding is the flip of the two tensor factors.

See more: kitaev-anyons p.73
See more: douglas-reutter-fusion-2-categories-4-manifolds p.40
See more: kitaev-anyons p.73 -/
noncomputable def fusionTheory (rep : M → FDRep k G) (h : fusionTheory.IsLabelling rep) :
    Σ V : M → M → M → ModuleCat.{u} k,
      (∀ a b c d : M, (⨁ e, V e c d ⊗[k] V a b e) ≃ₗ[k] (⨁ f, V a f d ⊗[k] V b c f)) ×
        (∀ a b c : M, V a b c ≃ₗ[k] V b a c) :=
  ⟨fun a b c => ModuleCat.of k (fusionTheory.space rep a b c),
    fusionTheory.fMove rep h, fusionTheory.rMove rep⟩

end Rep

end RepFusion
