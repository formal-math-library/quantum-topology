import Canon.Other.Proofs.Lemmas.QuantumInvariant.Decorate

/-!
# Decorations along a map of beads over a change of scalars

A linear map of the beads into an algebra over larger scalars carries formal words, tensors of
words and elements of the tensor square along. When it carries the beads of the legs, the crossing
elements and the beads of the extrema to given ones, it carries decorations to decorations.

## Main definitions

* `Canon.BeadCalculus.mapWord`, `mapPower`, `mapSquare`: the maps induced on words, on tensor
  powers and on tensor squares.

## Main statements

* `Canon.BeadCalculus.mapPower_decorate`: decorations go to decorations.
* `Canon.BeadCalculus.readFrom_mapWord`: the map commutes with reading words from their first
  letter, for an algebra map.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.BeadCalculus

open SlicedTangle SlicedTangle.StrandTrace

variable {k k' A A' : Type*} [CommRing k] [CommRing k'] [Algebra k k'] [Ring A] [Algebra k A]
  [Ring A'] [Algebra k A'] [Algebra k' A'] [IsScalarTower k k' A']

section Square

variable (k') in
/-- The map of tensor squares induced by a linear map, over larger scalars. -/
def mapSquare (φ : A →ₗ[k] A') : A ⊗[k] A →ₗ[k] A' ⊗[k'] A' :=
  TensorProduct.lift ((LinearMap.mk₂ k (fun a b : A' ↦ a ⊗ₜ[k'] b) TensorProduct.add_tmul
    (fun c a b ↦ by rw [TensorProduct.smul_tmul'])
    TensorProduct.tmul_add
    (fun c a b ↦ by
      rw [← algebraMap_smul k' c b, TensorProduct.tmul_smul, algebraMap_smul])).compl₁₂ φ φ)

@[simp]
theorem mapSquare_tmul (φ : A →ₗ[k] A') (a b : A) :
    mapSquare k' φ (a ⊗ₜ[k] b) = φ a ⊗ₜ[k'] φ b := rfl

end Square

section Power

variable {B B' : Type*} [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B']
  [Module k' B'] [IsScalarTower k k' B']

variable (k') in
/-- The map of tensor powers induced by a linear map, over larger scalars. -/
def mapPower (φ : B →ₗ[k] B') (n : ℕ) : (⨂[k] _ : Fin n, B) →ₗ[k] ⨂[k'] _ : Fin n, B' :=
  PiTensorProduct.lift (((PiTensorProduct.tprod k').restrictScalars k).compLinearMap fun _ ↦ φ)

@[simp]
theorem mapPower_tprod (φ : B →ₗ[k] B') {n : ℕ} (f : Fin n → B) :
    mapPower k' φ n (PiTensorProduct.tprod k f) = PiTensorProduct.tprod k' fun i ↦ φ (f i) := by
  simp [mapPower]

end Power

variable (k') in
/-- The map of formal words induced by a linear map, letter by letter. -/
def mapWord (φ : A →ₗ[k] A') : TensorAlgebra k A →ₐ[k] TensorAlgebra k' A' :=
  TensorAlgebra.lift k (((TensorAlgebra.ι k').restrictScalars k) ∘ₗ φ)

@[simp]
theorem mapWord_ι (φ : A →ₗ[k] A') (a : A) :
    mapWord k' φ (TensorAlgebra.ι k a) = TensorAlgebra.ι k' (φ a) := by
  simp [mapWord]

/-- An algebra map of the beads commutes with multiplying the letters of words. -/
theorem readFrom_mapWord (φ : A →ₐ[k] A') (w : TensorAlgebra k A) :
    readFrom (k := k') 0 (mapWord k' φ.toLinearMap w) = φ (readFrom (k := k) 0 w) := by
  rw [readFrom_zero, readFrom_zero]
  refine AlgHom.congr_fun (φ₁ := ((TensorAlgebra.lift k' LinearMap.id).restrictScalars k).comp
    (mapWord k' φ.toLinearMap)) (φ₂ := φ.comp (TensorAlgebra.lift k LinearMap.id))
    (TensorAlgebra.hom_ext (LinearMap.ext fun a ↦ ?_)) w
  simp

section Decorate

variable {κ : Type*} {s : List (TangleEnd κ)}
  {leg : Bool → A →ₗ[k] TensorAlgebra k A} {leg' : Bool → A' →ₗ[k'] TensorAlgebra k' A'}
  {φ : A →ₗ[k] A'} (hleg : ∀ b a, leg' b (φ a) = mapWord k' φ (leg b a))

include hleg in
/-- The map commutes with putting the legs of a crossing. -/
theorem comp_legWords (l r : List (TangleEnd κ)) (a b : TangleEnd κ) (o : Bool) (x y : A)
    (p : StrandTrace s (l ++ ([a, b] ++ r))) (f : Fin p.numPieces → TensorAlgebra k A) :
    mapWord k' φ ∘ legWords leg l r a b o x y p f =
      legWords leg' l r a b o (φ x) (φ y) p (mapWord k' φ ∘ f) := by
  simp only [legWords]
  cases o <;> cases a.2 <;> cases b.2 <;>
    simp [Function.comp_update, Function.update_apply, hleg, apply_ite (mapWord k' φ)]

/-- The map commutes with maxima. -/
theorem mapWord_comp_capWords (l r : List (TangleEnd κ)) (a : TangleEnd κ) (c : TensorAlgebra k A) :
    ∀ (p : StrandTrace s (l ++ ([a, a.flip] ++ r))) (f : Fin p.numPieces → TensorAlgebra k A),
      mapWord k' φ ∘ capWords l r a c p f = capWords l r a (mapWord k' φ c) p (mapWord k' φ ∘ f)
  | ⟨0, top, _⟩, _ => (top (StrandTrace.middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  | ⟨n + 1, top, bottom⟩, f => by
    simp only [capWords]
    split_ifs <;> simp [← Function.comp_assoc, Function.comp_update]

variable {cr : Bool → A ⊗[k] A} {cr' : Bool → A' ⊗[k'] A'}
  {cup cap : TangleEnd κ → TensorAlgebra k A} {cup' cap' : TangleEnd κ → TensorAlgebra k' A'}
  (hcr : ∀ o, cr' o = mapSquare k' φ (cr o)) (hcup : ∀ a, cup' a = mapWord k' φ (cup a))
  (hcap : ∀ a, cap' a = mapWord k' φ (cap a))

include hleg hcup hcap in
/-- The map commutes with sums over labels. -/
theorem mapPower_labelSum {ι : Type*} (S : Bool → Finset ι) (x y : Bool → ι → A) :
    ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
      (p : StrandTrace s t) (f : Fin p.numPieces → TensorAlgebra k A),
      mapPower k' (mapWord k' φ).toLinearMap _ (labelSum leg cup cap S x y w h p f) =
        labelSum leg' cup' cap' S (fun o e ↦ φ (x o e)) (fun o e ↦ φ (y o e)) w h p
          (mapWord k' φ ∘ f) := by
  intro t u w
  induction w generalizing t with
  | nil =>
    intro h p f
    simp [labelSum, Function.comp_def]
  | cons z w ih =>
    obtain ⟨l, g, r⟩ := z
    intro h p f
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    cases g with
    | crossing a b o =>
      simp only [labelSum]
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun e _ ↦
        (ih h₂ _ _).trans (congrArg _ (comp_legWords hleg l r a b o _ _ p _)))
    | cup a =>
      simp only [labelSum]
      refine (ih h₂ _ _).trans (congrArg _ ?_)
      rw [hcup]
      exact Fin.comp_snoc (mapWord k' φ) _ _
    | cap a =>
      simp only [labelSum]
      refine (ih h₂ _ _).trans (congrArg _ ?_)
      rw [hcap]
      exact mapWord_comp_capWords l r a _ p _
    | coupon box => exact nomatch box

include hleg hcr hcup hcap in
/-- **Decorations go to decorations.** -/
theorem mapPower_decorate {t : List (TangleEnd κ)} (d : SlicedTangle κ (NoCoupon κ) s t) :
    mapPower k' (mapWord k' φ).toLinearMap _ (decorate leg cr cup cap d) =
      decorate leg' cr' cup' cap' d := by
  classical
  choose S hS using fun o ↦ TensorProduct.exists_finset (R := k) (cr o)
  have hS' : ∀ o, cr' o = ∑ e ∈ S o, φ e.1 ⊗ₜ[k'] φ e.2 := fun o ↦ by
    rw [hcr, hS o, map_sum]
    simp
  rw [decorate, decorate, addWord_elementary leg cr cup cap S (fun _ e ↦ e.1) (fun _ e ↦ e.2) hS,
    addWord_elementary leg' cr' cup' cap' S (fun _ e ↦ φ e.1) (fun _ e ↦ φ e.2) hS']
  refine (mapPower_labelSum hleg hcup hcap S _ _ _ _ _ _).trans (congrArg _ ?_)
  funext i
  simp

end Decorate

end Canon.BeadCalculus

end
