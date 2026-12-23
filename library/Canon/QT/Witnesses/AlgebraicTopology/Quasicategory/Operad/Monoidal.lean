import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal
import Mathlib.Algebra.BigOperators.Fin

open CategoryTheory MonoidalCategory

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Monoidal

/-- The delooping `Bℤ`: a single object. -/
inductive BZ : Type
  | pt

/-- `Bℤ` as a category: endomorphisms `ℤ`, composition `+`. -/
instance : Category.{0} BZ where
  Hom _ _ := ℤ
  id _ := (0 : ℤ)
  comp f g := (f : ℤ) + g
  id_comp f := zero_add (f : ℤ)
  comp_id f := add_zero (f : ℤ)
  assoc f g h := add_assoc (f : ℤ) g h

/-- The integer of a morphism of `Bℤ`. -/
def toInt {X Y : BZ} (f : X ⟶ Y) : ℤ := f

/-- The morphism of `Bℤ` of an integer. -/
def ofInt {X Y : BZ} (a : ℤ) : X ⟶ Y := a

/-- The isomorphism `0` between any two objects of `Bℤ`. -/
def zeroIso (X Y : BZ) : X ≅ Y := ⟨ofInt 0, ofInt 0, add_zero (0 : ℤ), add_zero (0 : ℤ)⟩

/-- `Bℤ` is monoidal: `⊗` on morphisms is `+`, associator and unitors `0`. -/
instance : MonoidalCategory BZ where
  tensorObj _ _ := .pt
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := ofInt (toInt f + toInt g)
  tensorUnit := .pt
  associator _ _ _ := zeroIso _ _
  leftUnitor _ := zeroIso _ _
  rightUnitor _ := zeroIso _ _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := add_zero (0 : ℤ)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    add_add_add_comm (toInt f₁) (toInt f₂) (toInt g₁) (toInt g₂)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    (by ring : (toInt f₁ + toInt f₂) + toInt f₃ + 0 = 0 + (toInt f₁ + (toInt f₂ + toInt f₃)))
  leftUnitor_naturality f := (by ring : toInt f + 0 = 0 + toInt f)
  rightUnitor_naturality f := (by ring : toInt f + 0 = 0 + toInt f)
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- `Bℤ` is symmetric monoidal, with braiding `0`. -/
instance : SymmetricCategory BZ where
  braiding _ _ := zeroIso _ _
  braiding_naturality_right _ _ _ f := (by ring : toInt f + 0 = 0 + toInt f)
  braiding_naturality_left f _ := (by ring : toInt f + 0 = 0 + toInt f)
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

/-- Composition in `Bℤ` is addition. -/
theorem toInt_comp {X Y Z : BZ} (f : X ⟶ Y) (g : Y ⟶ Z) : toInt (f ≫ g) = toInt f + toInt g :=
  rfl

/-- Every `eqToHom` of `Bℤ` is `0`. -/
theorem toInt_eqToHom {X Y : BZ} (h : X = Y) : toInt (eqToHom h) = 0 := by subst h; rfl

/-- The unitor `fibreTensorIdHom` of `Bℤ` is `0`. -/
theorem toInt_fibreTensorIdHom {n : ℕ} (X : Fin n → BZ) (j : Fin n) :
    toInt (fibreTensorIdHom X j) = 0 :=
  (toInt_comp _ _).trans ((congrArg (· + _) (toInt_eqToHom _)).trans (add_zero 0))

/-- The ordered tensor of morphisms along a list is their sum. -/
theorem listTensorMap_eq {ι : Type} {X Y : ι → BZ} (φ : ∀ i, X i ⟶ Y i) (l : List ι) :
    toInt (listTensorMap φ l) = (l.map fun i => toInt (φ i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change toInt (φ i) + toInt (listTensorMap φ l) = _
    rw [ih, List.map_cons, List.sum_cons]

/-- A sum along a filtered list is a sum of `if`s. -/
theorem sum_map_filter {ι : Type} (p : ι → Bool) (a : ι → ℤ) (l : List ι) :
    ((l.filter p).map a).sum = (l.map fun i => if p i then a i else 0).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => by_cases h : p i <;> simp [h, ih]

/-- A sum over a fibre `f⁻¹(j)` is a sum over `Fin n`. -/
theorem sum_fibreList {n m : ℕ} (f : FinPointed.of n ⟶ FinPointed.of m) (j : Fin m)
    (a : Fin n → ℤ) : ((FinPointed.fibreList f j).map a).sum =
      ∑ i, if f.hom.toFun (some i) = some j then a i else 0 := by
  rw [FinPointed.fibreList, sum_map_filter, Fin.sum_univ_def]
  simp

/-- The fibrewise-sum identity: `∑_{(g∘f)(i)=k} aᵢ = ∑_{g(j)=k} ∑_{f(i)=j} aᵢ`. -/
theorem sum_fibre_comp {n m l : ℕ} (f : FinPointed.of n ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of l) (k : Fin l) (a : Fin n → ℤ) :
    (∑ i, if (f ≫ g).hom.toFun (some i) = some k then a i else 0) =
      ∑ j, if g.hom.toFun (some j) = some k then
        (∑ i, if f.hom.toFun (some i) = some j then a i else 0) else 0 := by
  have h : ∀ j, (if g.hom.toFun (some j) = some k then
      (∑ i, if f.hom.toFun (some i) = some j then a i else 0) else 0) =
        ∑ i, if f.hom.toFun (some i) = some j ∧ g.hom.toFun (some j) = some k then a i else 0 := by
    intro j
    split_ifs with hg
    · exact Finset.sum_congr rfl fun i _ => by simp [hg]
    · exact (Finset.sum_eq_zero fun i _ => by simp [hg]).symm
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if g.hom.toFun (f.hom.toFun (some i)) = some k then a i else 0) = _
  cases hf : f.hom.toFun (some i) with
  | none =>
    have : g.hom.toFun none = none := g.hom.map_point
    simp [this]
  | some j₀ =>
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp

/-- The ordered tensor of zero morphisms is `0`. -/
theorem toInt_listTensorMap_zero {ι : Type} {X Y : ι → BZ} (φ : ∀ i, X i ⟶ Y i)
    (h : ∀ i, toInt (φ i) = 0) (l : List ι) : toInt (listTensorMap φ l) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change toInt (φ i) + toInt (listTensorMap φ l) = 0
    rw [h i, ih, add_zero]

/-- The reassociation isomorphisms of `Bℤ`: all `0`, with their laws, where composition is written
as `+`: naturality (the fibrewise-sum identity), associativity, the two unit laws, and the
comparison with the braiding for the exchange of two factors.
See more: Lurie, Higher Algebra, Construction 2.0.0.1 (for the symmetric monoidal category `Bℤ`). -/
def deloopR :
    { μ : ∀ {n m l : ℕ} (f : FinPointed.of n ⟶ FinPointed.of m)
        (g : FinPointed.of m ⟶ FinPointed.of l) (X : Fin n → BZ) (k : Fin l),
        fibreTensor (f ≫ g) X k ≅ fibreTensor g (fibreTensor f X) k //
      (∀ (n m l : ℕ) (f : FinPointed.of n ⟶ FinPointed.of m)
        (g : FinPointed.of m ⟶ FinPointed.of l) (X Y : Fin n → BZ) (φ : ∀ i, X i ⟶ Y i)
        (k : Fin l),
        toInt (listTensorMap φ (FinPointed.fibreList (f ≫ g) k)) + toInt (μ f g Y k).hom =
          toInt (μ f g X k).hom +
            toInt (listTensorMap (fun j => listTensorMap φ (FinPointed.fibreList f j))
              (FinPointed.fibreList g k))) ∧
      (∀ (n m l p : ℕ) (f : FinPointed.of n ⟶ FinPointed.of m)
        (g : FinPointed.of m ⟶ FinPointed.of l) (h : FinPointed.of l ⟶ FinPointed.of p)
        (X : Fin n → BZ) (s : Fin p),
        toInt (μ (f ≫ g) h X s).hom +
            toInt (listTensorMap (fun k => (μ f g X k).hom) (FinPointed.fibreList h s)) =
          toInt (μ f (g ≫ h) X s).hom + toInt (μ g h (fibreTensor f X) s).hom) ∧
      (∀ (n l : ℕ) (g : FinPointed.of n ⟶ FinPointed.of l) (X : Fin n → BZ) (k : Fin l),
        toInt (μ (𝟙 (FinPointed.of n)) g X k).hom +
          toInt (listTensorMap (fibreTensorIdHom X) (FinPointed.fibreList g k)) = 0) ∧
      (∀ (n m : ℕ) (f : FinPointed.of n ⟶ FinPointed.of m) (X : Fin n → BZ) (j : Fin m),
        toInt (μ f (𝟙 (FinPointed.of m)) X j).hom +
          toInt (fibreTensorIdHom (fibreTensor f X) j) = 0) ∧
      (∀ (σ : FinPointed.of 2 ⟶ FinPointed.of 2) (X : Fin 2 → BZ),
        σ.hom.toFun (some (0 : Fin 2)) = some (1 : Fin 2) →
        σ.hom.toFun (some (1 : Fin 2)) = some (0 : Fin 2) →
        toInt (μ σ (FinPointed.fold 2) X 0).hom =
          toInt (BraidedCategory.braiding (X 0) (X 1)).hom) } :=
  ⟨fun _ _ _ _ => zeroIso _ _, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n m l f g X Y φ k
      change toInt (listTensorMap φ _) + 0 = 0 + toInt (listTensorMap _ _)
      rw [add_zero, zero_add, listTensorMap_eq, listTensorMap_eq]
      simp_rw [listTensorMap_eq]
      rw [sum_fibreList, sum_fibreList, sum_fibre_comp]
      simp_rw [sum_fibreList]
    · intro n m l p f g h X s
      change 0 + toInt (listTensorMap _ _) = (0 : ℤ) + 0
      rw [toInt_listTensorMap_zero]
      exact fun _ => rfl
    · intro n l g X k
      change 0 + toInt (listTensorMap (fibreTensorIdHom X) _) = (0 : ℤ)
      rw [zero_add]
      exact toInt_listTensorMap_zero _ (toInt_fibreTensorIdHom X) _
    · intro n m f X j
      change 0 + toInt (fibreTensorIdHom (fibreTensor f X) j) = (0 : ℤ)
      rw [zero_add]
      exact toInt_fibreTensorIdHom _ _
    · intro σ X _ _
      rfl⟩

/-- The object `[pt, pt]` of `Bℤ^⊗`.
See more: Lurie, Higher Algebra, Construction 2.0.0.1 (for the symmetric monoidal category `Bℤ`). -/
def pairObj : SymmetricOperators BZ := ⟨2, fun _ => .pt⟩

/-- The morphism `[pt, pt] → [pt]` of `Bℤ^⊗` over the active map `⟨2⟩ → ⟨1⟩` with component
`1 : pt ⊗ (pt ⊗ 𝟙) ⟶ pt`.
See more: Lurie, Higher Algebra, Construction 2.0.0.1 (for the symmetric monoidal category `Bℤ`). -/
def foldOne : SymmetricOperators.Hom pairObj ⟨1, fun _ => .pt⟩ :=
  ⟨FinPointed.fold 2, fun _ => ofInt 1⟩

/-- `Bℤ^⊗` is not thin: over the active map `⟨2⟩ → ⟨1⟩` there are morphisms with components
`1` and `0`. -/
theorem foldOne_ne : foldOne ≠ ⟨FinPointed.fold 2, fun _ => ofInt 0⟩ := fun h => by
  have := congrArg (fun φ : SymmetricOperators.Hom pairObj ⟨1, fun _ => .pt⟩ =>
    toInt (φ.comp 0)) h
  exact absurd this (by decide)

/-- Composition in `Bℤ^⊗` adds components: `foldOne ∘ id` has component `0 + (0 + 0) + 1`. -/
theorem id_comp_foldOne : toInt ((𝟙 pairObj ≫ foldOne : pairObj ⟶ _).comp 0) = 1 :=
  congrArg (fun φ : pairObj ⟶ _ => toInt (φ.comp 0)) (Category.id_comp foldOne)

end QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Monoidal

