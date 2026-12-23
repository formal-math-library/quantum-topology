/-
Tests for E_n-monoidal infinity-categories as diagrams.
-/
import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Monadicity.EvaluationTensored
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.Published3.InfinityCat.EnMonoidalDiagram

/-!
# Tests for `E_n`-monoidal infinity-categories as diagrams

* A diagram of quasicategories on `(Δⁿ)ᵒᵖ` is `E_n`-monoidal exactly if its relative nerve is an
  infinity-category with `n` compatible tensor products in the sense of
  `InfinityCat.IsDeltaMonoidal`.
* For `n = 1` the condition is that of a monoidal infinity-category: a simplicial object `A` with
  `A([m]) ≃ A([1])^m`.
* A commutative monoid is an example for every `n`.
* There is a unit, and a constant diagram on two points is no example.
-/

namespace Published3.EnMonoidalDiagram

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.Monadicity

noncomputable section

variable {n : ℕ}

/-! ### The relative nerve -/

/-- The functor that takes a multisimplex to the family of its entries. -/
def entries (n : ℕ) : DeltaN.{0} n ⥤ (Fin n → SimplexCategory) where
  obj I := I.shape
  map f := f

/-- A diagram of quasicategories is an `E_n`-monoidal infinity-category exactly if its relative
nerve is an infinity-category with `n` compatible tensor products. -/
theorem isDeltaMonoidal_relativeNerve_iff (X : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (hX : ∀ I, SSet.Quasicategory (X.obj I)) :
    IsDeltaMonoidal n (Export.relativeNerve.proj ((entries n).op ⋙ X)) ↔ IsEnMonoidalDiagram X := by
  have hF : ∀ i, SSet.Quasicategory (((entries n).op ⋙ X).obj i) := fun i => hX _
  have hp := isCoCartesianFibration_proj_comp hF (𝟙 (nerve (DeltaN.{0} n)ᵒᵖ))
  let e := fun I : Fin n → SimplexCategory =>
    fibreValueIso ((entries n).op ⋙ X) (𝟙 (nerve (DeltaN.{0} n)ᵒᵖ)) (op (DeltaN.of I))
  let T := fun I (c : DeltaN.Cell I) =>
    fibreTransport ((entries n).op ⋙ X) (𝟙 (nerve (DeltaN.{0} n)ᵒᵖ)) (DeltaN.cellHom.{0} I c).op
  have hT : ∀ I c, IsAssociatedFunctor
      (Export.relativeNerve.proj ((entries n).op ⋙ X) ≫ 𝟙 (nerve (DeltaN.{0} n)ᵒᵖ))
      (NDelta.cellEdge I c) (T I c) := fun I c =>
    isAssociatedFunctor_fibreTransport (DeltaN.cellHom.{0} I c).op hF _ rfl
  rw [← Category.comp_id (Export.relativeNerve.proj ((entries n).op ⋙ X))]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun I => ?_⟩
    obtain ⟨G, hG, hE⟩ := h I
    have h1 : IsEquivalence (Pi.lift (T I)) := hE.of_areNaturallyEquivalent
      (AreNaturallyEquivalent.pi_lift fun c => (hG c).areNaturallyEquivalent hp rfl (hT I c))
    have h2 := h1.piLift_conj (e I) fun _ => (e fun _ => ⦋1⦌).symm
    have key : ∀ c : DeltaN.Cell I, (e I).hom ≫ T I c ≫ (e fun _ => ⦋1⦌).inv =
        X.map (Quiver.Hom.op fun k => SimplexCategory.mkOfSucc (c k)) := fun c =>
      (Iso.hom_inv_id_assoc (e I) _).trans ((Iso.comp_inv_eq (e fun _ => ⦋1⦌)).2 rfl)
    exact (congrArg (fun f => IsEquivalence (Pi.lift f)) (funext key)).mp h2
  · intro h
    exact ⟨hp, fun I => ⟨T I, hT I, (h.segal I).piLift_conj (e I).symm fun _ => e fun _ => ⦋1⦌⟩⟩

/-! ### One tensor product -/

/-- A map to a product of copies may be indexed in another way. -/
theorem isEquivalence_piLift_iff {ι ι' : Type} (e : ι ≃ ι') {K Y : SSet.{u}} (f : ι' → (K ⟶ Y)) :
    IsEquivalence (Pi.lift fun i => f (e i)) ↔ IsEquivalence (Pi.lift f) := by
  have key : ∀ {ι ι' : Type} (e : ι ≃ ι') (f : ι' → (K ⟶ Y)),
      IsEquivalence (Pi.lift f) → IsEquivalence (Pi.lift fun i => f (e i)) := fun {ι ι'} e f h => by
    let w : (∏ᶜ fun _ : ι' => Y) ≅ ∏ᶜ fun _ : ι => Y :=
      { hom := Pi.lift fun i => Pi.π (fun _ : ι' => Y) (e i)
        inv := Pi.lift fun j => Pi.π (fun _ : ι => Y) (e.symm j)
        hom_inv_id := Pi.hom_ext _ _ fun j => by
          rw [Category.assoc, Pi.lift_π, Pi.lift_π, Category.id_comp]
          exact congrArg (fun k => (Pi.π (fun _ : ι' => Y) k : _ ⟶ Y)) (e.apply_symm_apply j)
        inv_hom_id := Pi.hom_ext _ _ fun i => by
          rw [Category.assoc, Pi.lift_π, Pi.lift_π, Category.id_comp]
          exact congrArg (fun k => (Pi.π (fun _ : ι => Y) k : _ ⟶ Y)) (e.symm_apply_apply i) }
    have h1 : (Iso.refl K).hom ≫ Pi.lift f ≫ w.hom = Pi.lift fun i => f (e i) :=
      Pi.hom_ext _ _ fun i => by simp [w]
    exact h1 ▸ h.iso_comp_iso (Iso.refl K) w
  refine ⟨fun h => ?_, key e f⟩
  simpa using key e.symm _ h

/-- For `n = 1` an `E_n`-monoidal infinity-category is a monoidal infinity-category: a simplicial
object `A` whose value at `[m]` is the product of `m` copies of its value at `[1]`, by the maps of
the intervals `{i, i + 1}`. -/
theorem isEnMonoidalDiagram_one_iff (A : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    IsEnMonoidalDiagram ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ A) ↔
      ∀ k : SimplexCategory, IsEquivalence
        (Pi.lift fun i : Fin k.len => A.map (SimplexCategory.mkOfSucc i).op :
          A.obj (op k) ⟶ ∏ᶜ fun _ : Fin k.len => A.obj (op ⦋1⦌)) := by
  have h : ∀ I : Fin 1 → SimplexCategory,
      IsEquivalence (segalMap ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ A) I) ↔
        IsEquivalence (Pi.lift fun i : Fin (I 0).len => A.map (SimplexCategory.mkOfSucc i).op :
          A.obj (op (I 0)) ⟶ ∏ᶜ fun _ : Fin (I 0).len => A.obj (op ⦋1⦌)) := fun I => by
    refine (isEquivalence_piLift_iff (Equiv.piUnique fun k => Fin (I k).len)
      fun i : Fin (I 0).len => A.map (SimplexCategory.mkOfSucc i).op).trans Iff.rfl
  exact ⟨fun hA k => (h fun _ => k).1 (hA.segal fun _ => k),
    fun hA => ⟨fun I => (h I).2 (hA (I 0))⟩⟩

/-! ### Examples -/

open DeltaMonoidalSanity SymmetricMonoidalSanity in
/-- Example.  The commutative monoid `M`: the value at `([i₁], …, [iₙ])` is the set of the families
of `i₁ ⋯ iₙ` elements of `M`, and the maps multiply the elements. -/
theorem isEnMonoidalDiagram_commMonoid (M : Type u) [CommMonoid M] (n : ℕ) :
    IsEnMonoidalDiagram ((DeltaN.lift.{u} n).op ⋙ (DeltaN.cut.{u} n ⋙ monoidFunctor M) ⋙
      (Functor.const SimplexCategoryᵒᵖ : Type u ⥤ SSet.{u})) := by
  refine ⟨fun I => ?_⟩
  have h := (isDeltaMonoidal_nerveMap_π_iff n (DeltaN.cut.{u} n ⋙ monoidFunctor M)).1
    (isDeltaMonoidal_commMonoid M n) I
  have := SSet.kanComplex_const ((DeltaN.cut.{u} n ⋙ monoidFunctor M).obj (op (DeltaN.of I)))
  have h1 := isIso_piLift (fun c : DeltaN.Cell I =>
    (Functor.const SimplexCategoryᵒᵖ : Type u ⥤ SSet.{u}).map
      ((DeltaN.cut.{u} n ⋙ monoidFunctor M).map (DeltaN.cellHom.{u} I c).op)) fun _ => h
  exact @isEquivalence_of_isIso _ _ _ h1 (inferInstanceAs (SSet.Quasicategory
    ((Functor.const SimplexCategoryᵒᵖ).obj
      ((DeltaN.cut.{u} n ⋙ monoidFunctor M).obj (op (DeltaN.of I))) : SSet.{u})))

/-- In a constant simplicial set the ends of an edge are equal. -/
theorem eq_of_edge_const {T : Type u}
    {x y : ((Functor.const SimplexCategoryᵒᵖ).obj T : SSet.{u}) _⦋0⦌} (e : SSet.Edge x y) : x = y :=
  e.src_eq.symm.trans e.tgt_eq

/-- There is an example for `n = 1` with two different objects: no object has arrows to both. -/
theorem exists_isEnMonoidalDiagram : ∃ X : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0},
    IsEnMonoidalDiagram X ∧ ∃ x y : (X.obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      ∀ w, IsEmpty (SSet.Edge w x) ∨ IsEmpty (SSet.Edge w y) := by
  refine ⟨_, isEnMonoidalDiagram_commMonoid ℤˣ 1, fun _ => 1, fun _ => -1, fun w => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := h
  have h1 := congrFun ((eq_of_edge_const e).symm.trans (eq_of_edge_const e')) ⟨0, by decide⟩
  exact absurd h1 (by decide)

/-- The unit: for `n ≥ 1` an `E_n`-monoidal infinity-category has an object. -/
theorem nonempty_underlying (hn : 0 < n) (X : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
    [h : IsEnMonoidalDiagram X] : Nonempty ((X.obj (op fun _ => ⦋1⦌)) _⦋0⦌) := by
  obtain ⟨-, -, G, -⟩ := h.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin n => ⦋0⦌) := ⟨fun c => (c ⟨0, hn⟩).elim0⟩
  let x : (Δ[0] : SSet.{u}) ⟶
      ∏ᶜ fun _ : DeltaN.Cell fun _ : Fin n => ⦋0⦌ => X.obj (op fun _ => ⦋1⦌) :=
    Pi.lift fun c => isEmptyElim c
  exact ⟨(X.map (Quiver.Hom.op fun _ => SimplexCategory.σ 0)).app _ (G.app _
    (SSet.yonedaEquiv x))⟩

/-- For `n ≥ 1` the constant diagram on two points is not an `E_n`-monoidal infinity-category. -/
theorem not_isEnMonoidalDiagram_const (hn : 0 < n) :
    ¬ IsEnMonoidalDiagram ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) : SSet.{u})) := by
  intro h
  obtain ⟨-, -, G, ⟨H, h₀, h₁, -⟩, -⟩ := h.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin n => ⦋0⦌) := ⟨fun c => (c ⟨0, hn⟩).elim0⟩
  have key : ∀ b : ULift.{u} Bool, b = G.app (op ⦋0⦌)
      ((segalMap ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) : SSet.{u}))
          fun _ => ⦋0⦌).app _ b) := fun b => by
    have h1 := (δ_one_component H b).trans congr($(NatTrans.congr_app h₀ (op ⦋0⦌)) b)
    have h2 := (δ_zero_component H b).trans congr($(NatTrans.congr_app h₁ (op ⦋0⦌)) b)
    exact h1.symm.trans h2
  have e : ∀ z z' : (∏ᶜ fun _ : DeltaN.Cell fun _ : Fin n => ⦋0⦌ =>
      ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) : SSet.{u})) _⦋0⦌, z = z' :=
    fun z z' => SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun c => isEmptyElim c)
  exact absurd (congrArg ULift.down ((key ⟨true⟩).trans
    ((congrArg _ (e _ _)).trans (key ⟨false⟩).symm))) (by decide)

end

end Published3.EnMonoidalDiagram
