/-
The extension of spaces for simple labels to all labels.
-/
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Core
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Spaces for all labels from spaces for simple labels

A family of spaces `V lab`, indexed by the labellings `lab` of a finite set of circles by classes
of simple objects, gives for objects `l i` at the circles the multilinear maps from the morphisms
`l i ⟶ (lab i).out` to `V lab`.  A decomposition of each `l i` into simple objects gives
coordinates on them: the values at the projections.

## Main definitions

* `BordismPresentation.ModularFunctor.Labels.coef`: the scalar of a morphism of simple objects.
* `BordismPresentation.ModularFunctor.Labels.Ext`: the extended space.
* `BordismPresentation.ModularFunctor.Labels.Ext.coordEquiv`: its coordinates.
-/

universe v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor.Labels

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C]

section Schur

/-- A morphism between the representatives of different classes is zero. -/
theorem eq_zero_of_ne {a b : SimpleClass C} (h : a ≠ b) (f : a.out ⟶ b.out) : f = 0 :=
  let := IsLocallyFinite.toAbelian ℂ C
  (SimpleClass.homOrthogonal_out (C := C)).eq_zero h f

/-- An endomorphism of a representative is a scalar. -/
theorem exists_eq_smul_id (a : SimpleClass C) (f : a.out ⟶ a.out) :
    ∃ z : ℂ, f = z • 𝟙 a.out :=
  FSymbol.exists_eq_smul_id_of_simple a.out f

/-- The scalars as the endomorphisms of a representative. -/
def scalarEquiv (a : SimpleClass C) : ℂ ≃ₗ[ℂ] (a.out ⟶ a.out) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ _ (𝟙 a.out)) ⟨fun x y h => by
      simp only [LinearMap.toSpanSingleton_apply] at h
      exact smul_id_injective ℂ (SimpleClass.id_out_ne_zero a) h, fun f => by
      obtain ⟨z, hz⟩ := exists_eq_smul_id a f
      exact ⟨z, by simpa using hz.symm⟩⟩

open Classical in
/-- The scalar of a morphism between representatives of classes of simple objects. -/
def coef (a b : SimpleClass C) : (a.out ⟶ b.out) →ₗ[ℂ] ℂ :=
  if h : a = b then (scalarEquiv b).symm.toLinearMap ∘ₗ
    Linear.leftComp ℂ b.out (eqToHom (congrArg SimpleClass.out h.symm))
  else 0

/-- A morphism between representatives is its scalar times the identity. -/
theorem eq_coef_smul {a b : SimpleClass C} (h : a = b) (f : a.out ⟶ b.out) :
    f = coef a b f • eqToHom (congrArg SimpleClass.out h) := by
  subst h
  have h1 : scalarEquiv a (coef a a f) = f := by simp [coef]
  conv_lhs => rw [← h1]
  simp only [eqToHom_refl]
  rfl

/-- The scalar of an identification of representatives is one. -/
@[simp]
theorem coef_eqToHom {a b : SimpleClass C} (h : a = b) :
    coef a b (eqToHom (congrArg SimpleClass.out h)) = 1 := by
  subst h
  have h1 := eq_coef_smul (rfl : a = a) (𝟙 a.out)
  have : (1 : ℂ) • 𝟙 a.out = coef a a (𝟙 a.out) • 𝟙 a.out := by simpa using h1
  simpa using (smul_id_injective ℂ (SimpleClass.id_out_ne_zero a) this).symm

/-- Objects decompose into representatives of classes of simple objects. -/
theorem nonempty_decomposition (X : C) :
    Nonempty (Decomposition (fun a : SimpleClass C => a.out) X) :=
  nonempty_decomposition_out ℂ X

end Schur

variable {ι : Type} [Fintype ι] (V : (ι → SimpleClass C) → FGModuleCat.{0} ℂ)

/-- The extension of `V` to all labels: for each simple labelling the multilinear maps from the
morphisms to its simple objects to its space. -/
abbrev Ext (l : ι → C) : Type (max u v) :=
  ∀ lab : ι → SimpleClass C, MultilinearMap ℂ (fun i => l i ⟶ (lab i).out) (V lab)

namespace Ext

variable {V} {l l' l'' : ι → C}

/-- Morphisms of labels act by precomposition. -/
def map (η : ∀ i, l i ⟶ l' i) : Ext V l →ₗ[ℂ] Ext V l' where
  toFun F lab := (F lab).compLinearMap fun i => Linear.leftComp ℂ (lab i).out (η i)
  map_add' F G := by ext; simp
  map_smul' z F := by ext; simp

omit [MonoidalCategory C] [IsFusion ℂ C] [Fintype ι] in
/-- The action of morphisms of labels on values. -/
@[simp]
theorem map_apply (η : ∀ i, l i ⟶ l' i) (F : Ext V l) (lab : ι → SimpleClass C)
    (φ : ∀ i, l' i ⟶ (lab i).out) : map η F lab φ = F lab fun i => η i ≫ φ i :=
  rfl

variable (D : ∀ i, Decomposition (fun a : SimpleClass C => a.out) (l i))

/-- The labellings by summands of the decompositions. -/
abbrev Coord : Type := ∀ i, Fin (D i).n

/-- The simple labelling of a choice of summands. -/
abbrev coordLab (c : Coord D) : ι → SimpleClass C := fun i => (D i).idx (c i)

variable (V) in
/-- The values at the projections. -/
def evalCoord : Ext V l →ₗ[ℂ] ∀ c : Coord D, V (coordLab D c) :=
  LinearMap.pi fun c =>
    { toFun := fun F => F (coordLab D c) fun i => (D i).π (c i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [MonoidalCategory C] [IsFusion ℂ C] [Fintype ι] in
/-- The coordinates are the values at the projections. -/
@[simp]
theorem evalCoord_apply (F : Ext V l) (c : Coord D) :
    evalCoord V D F c = F (coordLab D c) fun i => (D i).π (c i) :=
  rfl

/-- The components of a family of morphisms in the decompositions, as scalars. -/
def component (lab : ι → SimpleClass C) (c : Coord D) (i : ι) :
    (l i ⟶ (lab i).out) →ₗ[ℂ] ℂ :=
  coef ((D i).idx (c i)) (lab i) ∘ₗ Linear.leftComp ℂ (lab i).out ((D i).ι (c i))

open Classical in
/-- The element with given values at the projections. -/
def ofCoord (y : ∀ c : Coord D, V (coordLab D c)) : Ext V l := fun lab =>
  ∑ c : Coord D, if h : coordLab D c = lab then
    ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap (component D lab c)).smulRight
      (congrLab V h (y c))
  else 0

omit [Fintype ι] in
/-- The scalar of a projection at a summand. -/
theorem component_π (c c' : Coord D) (_h : coordLab D c' = coordLab D c) (i : ι) :
    component D (coordLab D c) c' i ((D i).π (c i)) = if c' i = c i then 1 else 0 := by
  simp only [component, LinearMap.comp_apply, Linear.leftComp_apply]
  split_ifs with he
  · generalize hj : c' i = j at he ⊢
    subst he
    rw [(D i).ι_π]
    exact coef_eqToHom rfl
  · rw [(D i).ι_π_ne _ _ he, map_zero]

/-- The element with given coordinates has these coordinates. -/
theorem evalCoord_ofCoord (y : ∀ c : Coord D, V (coordLab D c)) :
    evalCoord V D (ofCoord D y) = y := by
  classical
  funext c
  simp only [evalCoord_apply, ofCoord, sum_apply]
  rw [Finset.sum_eq_single c]
  · simp [component_π D c c rfl]
  · intro c' _ hc
    split_ifs with h
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
      simp only [MultilinearMap.smulRight_apply, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebra_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_smul]
      rw [component_π D c c' h, if_neg hi]
    · rfl
  · simp

/-- The coordinates determine an element. -/
theorem evalCoord_injective : Function.Injective (evalCoord V D) := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  refine funext fun lab => MultilinearMap.ext fun φ => ?_
  classical
  have hφ : φ = fun i => ∑ j, (D i).π j ≫ (D i).ι j ≫ φ i :=
    funext fun i => ((D i).total_comp (φ i)).symm
  rw [hφ, MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h : coordLab D c = lab
  · subst h
    have hs : (fun i => (D i).π (c i) ≫ (D i).ι (c i) ≫ φ i) = fun i =>
        component D (coordLab D c) c i (φ i) • (D i).π (c i) := by
      funext i
      conv_lhs => rw [eq_coef_smul rfl ((D i).ι (c i) ≫ φ i)]
      simp [component, coordLab]
    rw [hs, MultilinearMap.map_smul_univ]
    have h0 := congrFun hF c
    simp only [evalCoord_apply, Pi.zero_apply] at h0
    rw [h0, smul_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine (F lab).map_coord_zero i ?_
    rw [eq_zero_of_ne hi ((D i).ι (c i) ≫ φ i), Limits.comp_zero]

variable (V) in
/-- The coordinates of the extended space given by decompositions of the labels. -/
def coordEquiv : Ext V l ≃ₗ[ℂ] ∀ c : Coord D, V (coordLab D c) :=
  LinearEquiv.ofBijective (evalCoord V D)
    ⟨evalCoord_injective D, fun y => ⟨ofCoord D y, evalCoord_ofCoord D y⟩⟩

variable (V) in
/-- The extended spaces are finite-dimensional. -/
theorem finite (l : ι → C) : Module.Finite ℂ (Ext V l) :=
  have D := fun i => (nonempty_decomposition (l i)).some
  Module.Finite.equiv (coordEquiv V D).symm

end Ext

/-- The extended spaces in coordinates, as a functor of the labels. -/
def extFunctor : (ι → C) ⥤ FGModuleCat.{0} ℂ where
  obj l := FGModuleCat.of ℂ (Fin (Module.finrank ℂ (Ext V l)) → ℂ)
  map {l l'} η := FGModuleCat.ofHom
    ((have := Ext.finite V l'; (Module.finBasis ℂ (Ext V l')).equivFun).toLinearMap ∘ₗ
      Ext.map η ∘ₗ
      (have := Ext.finite V l; (Module.finBasis ℂ (Ext V l)).equivFun).symm.toLinearMap)
  map_id l := FGModuleCat.hom_ext <| LinearMap.ext fun x => by
    have := Ext.finite V l
    change (Module.finBasis ℂ (Ext V l)).equivFun (Ext.map (𝟙 l) _) = x
    refine (congrArg _ ?_).trans (LinearEquiv.apply_symm_apply _ x)
    refine funext fun lab => MultilinearMap.ext fun φ => ?_
    simp
  map_comp {l m n} η ξ := FGModuleCat.hom_ext <| LinearMap.ext fun x => by
    have := Ext.finite V m
    have := Ext.finite V n
    change (Module.finBasis ℂ (Ext V n)).equivFun (Ext.map (η ≫ ξ) _) =
      (Module.finBasis ℂ (Ext V n)).equivFun (Ext.map ξ
        ((Module.finBasis ℂ (Ext V m)).equivFun.symm
          ((Module.finBasis ℂ (Ext V m)).equivFun (Ext.map η _))))
    rw [LinearEquiv.symm_apply_apply]
    refine congrArg _ (funext fun lab => MultilinearMap.ext fun φ => ?_)
    simp

/-- The space of a labelling in the functor is the extended space. -/
def extEquiv (l : ι → C) : (extFunctor V).obj l ≃ₗ[ℂ] Ext V l :=
  have := Ext.finite V l
  (Module.finBasis ℂ (Ext V l)).equivFun.symm

/-- The functor acts by precomposition. -/
theorem extEquiv_map {l l' : ι → C} (η : l ⟶ l') (x : (extFunctor V).obj l) :
    extEquiv V l' ((extFunctor V).map η x) = Ext.map η (extEquiv V l x) := by
  have := Ext.finite V l'
  exact (Module.finBasis ℂ (Ext V l')).equivFun.symm_apply_apply _

end BordismPresentation.ModularFunctor.Labels

end
