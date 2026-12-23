/-
Extended spaces whose values on simple labels are morphisms into a word.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Space

/-!
# Morphisms into a word of arbitrary objects

When the spaces of the simple labellings are the morphisms from a fixed object into the product of
the labels, the extended spaces are the morphisms from it into the product of the objects.

## Main results

* `BordismPresentation.ModularFunctor.Labels.wordMultilinear`: `TensorCat.tensorWordMap` is
  multilinear.
* `BordismPresentation.ModularFunctor.Labels.Ext.wordEquiv`: the isomorphism.
-/

universe v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor.Labels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Conjugated products compose factor by factor. -/
theorem sandwich_comp {U V W X Y Z A B D : C} (p : U = X ⊗ A) (q : Y ⊗ B = V) (r : Z ⊗ D = W)
    (f : X ⟶ Y) (g : A ⟶ B) (f' : Y ⟶ Z) (g' : B ⟶ D) :
    (eqToHom p ≫ (f ⊗ₘ g) ≫ eqToHom q) ≫ eqToHom q.symm ≫ (f' ⊗ₘ g') ≫ eqToHom r =
      eqToHom p ≫ (f ≫ f' ⊗ₘ g ≫ g') ≫ eqToHom r := by
  subst p q r
  simp

/-- A conjugated product of identities is the identity. -/
theorem sandwich_id {U X A : C} (p : U = X ⊗ A) :
    eqToHom p ≫ (𝟙 X ⊗ₘ 𝟙 A) ≫ eqToHom p.symm = 𝟙 U := by
  subst p
  simp

/-- The product of identities is the identity. -/
theorem tensorWordMap_id :
    ∀ {n : ℕ} (f : Fin n → C), tensorWordMap (fun k => 𝟙 (f k)) = 𝟙 _
  | 0, _ => by simp [tensorWordMap]
  | n + 1, f => by
    rw [tensorWordMap, tensorWordMap_id]
    exact sandwich_id _

/-- The product of composites is the composite of the products. -/
theorem tensorWordMap_comp : ∀ {n : ℕ} {f g h : Fin n → C} (η : ∀ k, f k ⟶ g k)
    (ξ : ∀ k, g k ⟶ h k),
    tensorWordMap η ≫ tensorWordMap ξ = tensorWordMap fun k => η k ≫ ξ k
  | 0, _, _, _, _, _ => by simp [tensorWordMap]
  | n + 1, f, g, h, η, ξ => by
    rw [tensorWordMap, tensorWordMap, tensorWordMap,
      ← tensorWordMap_comp (fun k => η k.succ) (fun k => ξ k.succ)]
    exact sandwich_comp _ _ _ _ _ _ _

variable [Preadditive C] [Linear ℂ C] [IsFusion ℂ C]

/-- Conjugated products are bilinear in their factors. -/
theorem sandwich_linear {U V X Y A B : C} (p : U = X ⊗ A) (q : Y ⊗ B = V) :
    (∀ (f f' : X ⟶ Y) (g : A ⟶ B), eqToHom p ≫ ((f + f') ⊗ₘ g) ≫ eqToHom q =
        eqToHom p ≫ (f ⊗ₘ g) ≫ eqToHom q + eqToHom p ≫ (f' ⊗ₘ g) ≫ eqToHom q) ∧
      (∀ (f : X ⟶ Y) (g g' : A ⟶ B), eqToHom p ≫ (f ⊗ₘ (g + g')) ≫ eqToHom q =
        eqToHom p ≫ (f ⊗ₘ g) ≫ eqToHom q + eqToHom p ≫ (f ⊗ₘ g') ≫ eqToHom q) ∧
      ∀ (z : ℂ) (f : X ⟶ Y) (g : A ⟶ B),
        eqToHom p ≫ ((z • f) ⊗ₘ g) ≫ eqToHom q = z • (eqToHom p ≫ (f ⊗ₘ g) ≫ eqToHom q) ∧
          eqToHom p ≫ (f ⊗ₘ (z • g)) ≫ eqToHom q = z • (eqToHom p ≫ (f ⊗ₘ g) ≫ eqToHom q) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  subst p q
  simp [MonoidalCategory.tensorHom_def]

/-- The product of a family with one sum is the sum of the products. -/
theorem tensorWordMap_update : ∀ {n : ℕ} {f g : Fin n → C} (η : ∀ k, f k ⟶ g k) (k : Fin n),
    (∀ a b : f k ⟶ g k, tensorWordMap (Function.update η k (a + b)) =
        tensorWordMap (Function.update η k a) + tensorWordMap (Function.update η k b)) ∧
      ∀ (z : ℂ) (a : f k ⟶ g k), tensorWordMap (Function.update η k (z • a)) =
        z • tensorWordMap (Function.update η k a)
  | 0, _, _, _, k => k.elim0
  | n + 1, f, g, η, k => by
    induction k using Fin.cases with
    | zero =>
      have h : ∀ a : f 0 ⟶ g 0,
          (fun i : Fin n => Function.update η 0 a i.succ) = fun i : Fin n => η i.succ :=
        fun a => funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
      refine ⟨fun a b => ?_, fun z a => ?_⟩
      · rw [tensorWordMap, tensorWordMap, tensorWordMap, h, h, h, Function.update_self,
          Function.update_self, Function.update_self]
        exact (sandwich_linear _ _).1 a b _
      · rw [tensorWordMap, tensorWordMap, h, h, Function.update_self, Function.update_self]
        exact ((sandwich_linear _ _).2.2 z a _).1
    | succ k =>
      have h : ∀ a : f k.succ ⟶ g k.succ,
          (fun i : Fin n => Function.update η k.succ a i.succ) =
          Function.update (fun i => η i.succ) k a := fun a => funext fun i => by
        by_cases hi : i = k
        · subst hi; simp
        · rw [Function.update_of_ne hi, Function.update_of_ne (mt (Fin.succ_injective n ·) hi)]
      have h0 : ∀ a : f k.succ ⟶ g k.succ, Function.update η k.succ a 0 = η 0 :=
        fun a => Function.update_of_ne (Fin.succ_ne_zero k).symm _ _
      obtain ⟨hadd, hsmul⟩ := tensorWordMap_update (fun i => η i.succ) k
      refine ⟨fun a b => ?_, fun z a => ?_⟩
      · rw [tensorWordMap, tensorWordMap, tensorWordMap, h, h, h, h0, h0, h0, hadd]
        exact (sandwich_linear _ _).2.1 _ _ _
      · rw [tensorWordMap, tensorWordMap, h, h, h0, h0, hsmul]
        exact ((sandwich_linear _ _).2.2 z _ _).2

/-- The product of morphisms of the letters is multilinear. -/
def wordMultilinear {n : ℕ} (f g : Fin n → C) :
    MultilinearMap ℂ (fun k => f k ⟶ g k) (tensorWord (List.ofFn f) ⟶ tensorWord (List.ofFn g)) :=
  MultilinearMap.mk' tensorWordMap (fun η k => (tensorWordMap_update η k).1)
    fun η k => (tensorWordMap_update η k).2

namespace Ext

variable {ι : Type} {n : ℕ}

/-- The product along a numbering of the index type, as a multilinear map. -/
def pullWord (o : Fin n ≃ ι) (f g : ι → C) :
    MultilinearMap ℂ (fun i => f i ⟶ g i)
      (tensorWord (List.ofFn fun k => f (o k)) ⟶ tensorWord (List.ofFn fun k => g (o k))) where
  toFun η := tensorWordMap fun k => η (o k)
  map_update_add' η i a b := by
    obtain ⟨k, rfl⟩ := o.surjective i
    simp only [Function.update_comp_eq_of_injective' η o.injective k]
    exact (tensorWordMap_update (f := fun j => f (o j)) (g := fun j => g (o j)) _ k).1 a b
  map_update_smul' η i z a := by
    obtain ⟨k, rfl⟩ := o.surjective i
    simp only [Function.update_comp_eq_of_injective' η o.injective k]
    exact (tensorWordMap_update (f := fun j => f (o j)) (g := fun j => g (o j)) _ k).2 z a

/-- The value of the multilinear product. -/
@[simp]
theorem pullWord_apply (o : Fin n ≃ ι) {f g : ι → C} (η : ∀ i, f i ⟶ g i) :
    pullWord o f g η = tensorWordMap fun k => η (o k) :=
  rfl

variable [Fintype ι] {V : (ι → SimpleClass C) → FGModuleCat.{0} ℂ} (o : Fin n ≃ ι) (Z : C)
  (e : ∀ lab, V lab ≃ₗ[ℂ] (Z ⟶ tensorWord (List.ofFn fun k => (lab (o k)).out))) (l : ι → C)

/-- A morphism into the word as an element of the extended space. -/
def ofWord : (Z ⟶ tensorWord (List.ofFn fun k => l (o k))) →ₗ[ℂ] Ext V l where
  toFun u lab := ((e lab).symm.toLinearMap ∘ₗ Linear.leftComp ℂ _ u).compMultilinearMap
    (pullWord o l fun i => (lab i).out)
  map_add' u u' := by
    refine funext fun lab => MultilinearMap.ext fun φ => ?_
    simp [Preadditive.add_comp]
  map_smul' z u := by
    refine funext fun lab => MultilinearMap.ext fun φ => ?_
    simp [Linear.smul_comp]

omit [Fintype ι] in
/-- The values of a morphism into the word. -/
theorem ofWord_apply (u : Z ⟶ tensorWord (List.ofFn fun k => l (o k))) (lab : ι → SimpleClass C)
    (φ : ∀ i, l i ⟶ (lab i).out) :
    ofWord o Z e l u lab φ = (e lab).symm (u ≫ tensorWordMap fun k => φ (o k)) :=
  rfl

/-- Morphisms into the word are the elements of the extended space. -/
theorem ofWord_bijective : Function.Bijective (ofWord o Z e l) := by
  classical
  have D := fun i => (nonempty_decomposition (l i)).some
  have hid : (∑ c : Coord D, pullWord o l l fun i => (D i).π (c i) ≫ (D i).ι (c i)) = 𝟙 _ := by
    rw [← (pullWord o l l).map_sum (fun i j => (D i).π j ≫ (D i).ι j)]
    simp only [(D _).total, pullWord_apply, tensorWordMap_id]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    rw [← Category.comp_id u, ← hid, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    have h := congrArg (fun F : Ext V l => e _ (F (coordLab D c) fun i => (D i).π (c i))) hu
    simp only [ofWord_apply, LinearEquiv.apply_symm_apply, Pi.zero_apply,
      zero_apply, map_zero] at h
    rw [pullWord_apply, ← tensorWordMap_comp (fun k => (D (o k)).π (c (o k)))
      (fun k => (D (o k)).ι (c (o k))), ← Category.assoc, h, Limits.zero_comp]
  · intro F
    let y : ∀ c : Coord D, Z ⟶ tensorWord (List.ofFn fun k => (coordLab D c (o k)).out) :=
      fun c => e _ (F (coordLab D c) fun i => (D i).π (c i))
    refine ⟨∑ c, y c ≫ tensorWordMap fun k => (D (o k)).ι (c (o k)),
      evalCoord_injective D (funext fun c => ?_)⟩
    rw [evalCoord_apply, ofWord_apply, evalCoord_apply, LinearEquiv.symm_apply_eq,
      Preadditive.sum_comp, Finset.sum_eq_single c]
    · rw [Category.assoc, tensorWordMap_comp]
      simp only [(D _).ι_π, tensorWordMap_id, Category.comp_id]
      rfl
    · intro c' _ hc
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
      obtain ⟨k, rfl⟩ := o.surjective i
      rw [Category.assoc, tensorWordMap_comp]
      convert Limits.comp_zero
      exact (wordMultilinear _ _).map_coord_zero (m := fun j =>
        (D (o j)).ι (c' (o j)) ≫ (D (o j)).π (c (o j))) k ((D (o k)).ι_π_ne _ _ hi)
    · simp

/-- Morphisms into the word as the extended space. -/
def wordEquiv : (Z ⟶ tensorWord (List.ofFn fun k => l (o k))) ≃ₗ[ℂ] Ext V l :=
  LinearEquiv.ofBijective (ofWord o Z e l) (ofWord_bijective o Z e l)

/-- The values of a morphism into the word in the extended space. -/
theorem wordEquiv_apply (u : Z ⟶ tensorWord (List.ofFn fun k => l (o k)))
    (lab : ι → SimpleClass C) (φ : ∀ i, l i ⟶ (lab i).out) :
    wordEquiv o Z e l u lab φ = (e lab).symm (u ≫ tensorWordMap fun k => φ (o k)) :=
  rfl

/-- Morphisms of labels compose with the word. -/
theorem map_wordEquiv {l' : ι → C} (η : ∀ i, l i ⟶ l' i)
    (u : Z ⟶ tensorWord (List.ofFn fun k => l (o k))) :
    map η (wordEquiv o Z e l u) = wordEquiv o Z e l' (u ≫ tensorWordMap fun k => η (o k)) := by
  refine funext fun lab => MultilinearMap.ext fun φ => ?_
  rw [map_apply, wordEquiv_apply, wordEquiv_apply, Category.assoc, tensorWordMap_comp]

end Ext

end BordismPresentation.ModularFunctor.Labels

end
