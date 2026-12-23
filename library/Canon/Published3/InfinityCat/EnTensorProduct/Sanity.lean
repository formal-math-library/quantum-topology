/-
Tests for tensor products in an E_n-monoidal infinity-category.
-/
import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.MonoidalTensorExists
import Canon.Lemmas.Links3.InfinityCat.MonoidDiagram
import Canon.Published3.InfinityCat.EnMonoidalDiagram.Sanity
import Canon.Published3.InfinityCat.EnTensorProduct

/-!
# Tests for tensor products in an `E_n`-monoidal infinity-category

* In an `E_n`-monoidal infinity-category every grid has a tensor product, and it is unique up to
  equivalence.
* The tensor products of a grid with one cell are the functors equivalent to its member.
* For a monoid: the tensor product of a list of elements is their product in order, and the tensor
  product of `x` and `y` is `x * y`.
* For `n = 1` the tensor products are those of the monoidal infinity-category that the relative
  nerve of the diagram is, in the sense of `InfinityCat.IsMonoidalProduct`.
-/

namespace Published3.EnTensorProductSanity

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat EnMonoidalDiagram

section General

variable {n : ℕ} {X : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}

/-- The restrictions to the cells are the components of the Segal map. -/
theorem comp_segalMap (I : Fin n → SimplexCategory) (F : K ⟶ X.obj (op I)) :
    F ≫ segalMap X I = Pi.lift fun c : DeltaN.Cell I =>
      F ≫ X.map (Quiver.Hom.op fun k => SimplexCategory.mkOfSucc (c k)) :=
  Pi.hom_ext _ _ fun c => by simp [segalMap]

/-- **Existence.** Every grid has a tensor product. -/
theorem exists_isTensorProduct [IsEnMonoidalDiagram X] (I : Fin n → SimplexCategory)
    (f : DeltaN.Cell I → (K ⟶ X.obj (op fun _ => ⦋1⦌))) : ∃ g, IsTensorProduct X I f g := by
  obtain ⟨_, _, G, _, h⟩ := IsEnMonoidalDiagram.segal (X := X) I
  refine ⟨_, Pi.lift f ≫ G, fun c => ?_, areNaturallyEquivalent_refl _⟩
  simpa [segalMap] using (h.comp_left (Pi.lift f)).comp_right (Pi.π _ c)

/-- **Uniqueness.** Tensor products of equivalent grids are equivalent. -/
theorem areNaturallyEquivalent [IsEnMonoidalDiagram X] {I : Fin n → SimplexCategory}
    {f f' : DeltaN.Cell I → (K ⟶ X.obj (op fun _ => ⦋1⦌))} {g g' : K ⟶ X.obj (op fun _ => ⦋1⦌)}
    (h : IsTensorProduct X I f g) (h' : IsTensorProduct X I f' g')
    (hf : ∀ c, AreNaturallyEquivalent (f c) (f' c)) : AreNaturallyEquivalent g g' := by
  obtain ⟨F, hF, hg⟩ := h
  obtain ⟨F', hF', hg'⟩ := h'
  obtain ⟨_, _, G, e, _⟩ := IsEnMonoidalDiagram.segal (X := X) I
  have := (IsEnMonoidalDiagram.segal (X := X) fun _ => ⦋1⦌).1
  have key : AreNaturallyEquivalent (F ≫ segalMap X I) (F' ≫ segalMap X I) := by
    rw [comp_segalMap, comp_segalMap]
    exact .pi_lift fun c => ((hF c).trans (hf c)).trans (hF' c).symm
  have hFF : AreNaturallyEquivalent F F' := by
    have h₁ := e.comp_left F
    have h₂ := e.comp_left F'
    rw [Category.comp_id, ← Category.assoc] at h₁ h₂
    exact (h₁.trans (key.comp_right G)).trans h₂.symm
  exact (hg.symm.trans (hFF.comp_right _)).trans hg'

/-- The tensor products of a grid with one cell are the functors equivalent to its member. -/
theorem isTensorProduct_one_iff [IsEnMonoidalDiagram X] (f g : K ⟶ X.obj (op fun _ => ⦋1⦌)) :
    IsTensorProduct X (fun _ => ⦋1⦌) (fun _ => f) g ↔ AreNaturallyEquivalent f g := by
  have h₀ : SimplexCategory.mkOfSucc (0 : Fin 1) = 𝟙 ⦋1⦌ := by decide
  have h₁ (F : K ⟶ X.obj (op fun _ => ⦋1⦌)) (c : DeltaN.Cell fun _ : Fin n => ⦋1⦌) :
      F ≫ X.map (Quiver.Hom.op fun k => SimplexCategory.mkOfSucc (c k)) = F := by
    have : (fun k => SimplexCategory.mkOfSucc (c k)) = 𝟙 (fun _ : Fin n => ⦋1⦌) :=
      funext fun k => by
        rw [show c k = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _, h₀]
        rfl
    rw [this]
    exact (congrArg (F ≫ ·) (X.map_id _)).trans (Category.comp_id F)
  have h₂ : SimplexCategory.diag 1 = 𝟙 ⦋1⦌ := by decide
  have h₃ (F : K ⟶ X.obj (op fun _ => ⦋1⦌)) :
      F ≫ X.map (Quiver.Hom.op fun _ => SimplexCategory.diag 1) = F := by
    rw [h₂]
    exact (congrArg (F ≫ ·) (X.map_id _)).trans (Category.comp_id F)
  have := (IsEnMonoidalDiagram.segal (X := X) fun _ => ⦋1⦌).1
  constructor
  · rintro ⟨F, hF, hg⟩
    have hf := hF fun _ => (0 : Fin 1)
    rw [h₁] at hf
    exact hf.symm.trans ((h₃ F) ▸ hg)
  · refine fun h => ⟨f, fun c => ?_, (h₃ f).symm ▸ h⟩
    rw [h₁]
    exact areNaturallyEquivalent_refl _

end General

/-! ### Values -/

open monoidDiagram

/-- **The tensor product of a list of elements of a monoid is their product, in order.** -/
theorem isTensorProduct_monoidDiagram_iff (M : Type) [Monoid M] (k : ℕ) (v : Fin k → M) (z : M) :
    IsTensorProduct (monoidDiagram M) (fun _ => ⦋k⦌) (fun c => object (v (c 0))) (object z) ↔
      z = (List.ofFn v).prod := by
  constructor
  · rintro ⟨F, hF, hg⟩
    let pt : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 Δ[0])
    let w : Fin k → M := F.app _ pt
    have hw : w = v := funext fun i =>
      (congrFun (barMap_cell w i) 0).symm.trans
        (congrFun ((hF fun _ => i).app_eq (fun _ => rfl) pt) (0 : Fin 1))
    have hz := congrFun (hg.app_eq (fun _ => rfl) pt) (0 : Fin 1)
    rw [← hw]
    exact hz.symm.trans (congrFun (barMap_diag w) 0)
  · rintro rfl
    refine ⟨family (fun _ => ⦋k⦌) v, fun c => ?_, ?_⟩
    · rw [family_cell]
      exact areNaturallyEquivalent_refl _
    · rw [family_diag]
      exact areNaturallyEquivalent_refl _

/-- **The tensor product of two elements of a monoid is their product, the left one first.** -/
theorem isBinaryTensorProduct_monoidDiagram_iff (M : Type) [Monoid M] (x y z : M) :
    IsBinaryTensorProduct (monoidDiagram M) 0 (object x) (object y) (object z) ↔ z = x * y := by
  have h (I : Fin 1 → SimplexCategory) (hI : I = fun _ => ⦋2⦌) :
      IsTensorProduct (monoidDiagram M) I
        (fun c => if (c 0 : ℕ) = 0 then object x else object y) (object z) ↔ z = x * y := by
    subst hI
    have hf (j : Fin 2) : (if (j : ℕ) = 0 then object x else object y) = object (![x, y] j) := by
      fin_cases j <;> rfl
    rw [show (fun c : DeltaN.Cell fun _ : Fin 1 => ⦋2⦌ => if (c 0 : ℕ) = 0 then object x else
      object y) = fun c => object (![x, y] (c 0)) from funext fun c => hf (c 0),
      isTensorProduct_monoidDiagram_iff]
    simp
  exact h _ (Function.update_eq_const_of_subsingleton _ _ _)

/-! ### The tensor product of a monoidal infinity-category -/

section RelativeNerve

open MonoidalCategory CartesianMonoidalCategory InfinityCat.Monadicity

/-- A functor that has given composites up to equivalence, moved along isomorphisms. -/
theorem exists_functor {A A' B B' : SSet.{u}} [SSet.Quasicategory A'] (e : A ≅ A') (e₂ : B ≅ B')
    {p₀ p₁ d : B ⟶ A} {F₀ F₁ D : B' ⟶ A'}
    (h₀ : AreNaturallyEquivalent F₀ (e₂.inv ≫ p₀ ≫ e.hom))
    (h₁ : AreNaturallyEquivalent F₁ (e₂.inv ≫ p₁ ≫ e.hom))
    (hD : AreNaturallyEquivalent D (e₂.inv ≫ d ≫ e.hom)) {G : A' ⊗ A' ⟶ B'} {T : A' ⊗ A' ⟶ A'}
    (hG : AreNaturallyEquivalent (G ≫ lift F₀ F₁) (𝟙 _)) (hT : AreNaturallyEquivalent (G ≫ D) T) :
    ∃ F : A ⊗ A ⟶ B, AreNaturallyEquivalent (F ≫ p₀) (fst A A) ∧
      AreNaturallyEquivalent (F ≫ p₁) (snd A A) ∧
        AreNaturallyEquivalent (F ≫ d) ((e.hom ⊗ₘ e.hom) ≫ T ≫ e.inv) := by
  have key {p : B ⟶ A} {F' : B' ⟶ A'} {S : A' ⊗ A' ⟶ A'}
      (h : AreNaturallyEquivalent F' (e₂.inv ≫ p ≫ e.hom))
      (h' : AreNaturallyEquivalent (G ≫ F') S) :
      AreNaturallyEquivalent (((e.hom ⊗ₘ e.hom) ≫ G ≫ e₂.inv) ≫ p)
        ((e.hom ⊗ₘ e.hom) ≫ S ≫ e.inv) := by
    have := (((h.symm.comp_left G).trans h').comp_left (e.hom ⊗ₘ e.hom)).comp_right e.inv
    simpa using this
  refine ⟨(e.hom ⊗ₘ e.hom) ≫ G ≫ e₂.inv, ?_, ?_, key hD hT⟩
  · simpa using key (S := fst A' A') h₀ (by simpa using hG.comp_right (fst A' A'))
  · simpa using key (S := snd A' A') h₁ (by simpa using hG.comp_right (snd A' A'))

variable {X : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

variable (X) in
/-- The relative nerve of a diagram. -/
noncomputable def proj : Export.relativeNerve ((entries 1).op ⋙ X) ⟶ NDelta.{0} 1 :=
  Export.relativeNerve.proj ((entries 1).op ⋙ X)

variable (X) in
/-- The value at a simplex is the fibre of the relative nerve. -/
noncomputable def valueIso (I : Fin 1 → SimplexCategory) :
    X.obj (op I) ≅ (fibre (proj X) (NDelta.pt I) : SSet.{0}) :=
  fibreValueIso ((entries 1).op ⋙ X) (𝟙 (nerve (DeltaN.{0} 1)ᵒᵖ)) (op (DeltaN.of I))

variable (X) in
/-- The underlying infinity-categories agree. -/
noncomputable def underlyingIso :
    X.obj (op fun _ => ⦋1⦌) ≅ (deltaUnderlying 1 (proj X) : SSet.{0}) :=
  valueIso X fun _ => ⦋1⦌

/-- A functor of the relative nerve between two fibres is the functor between the values. -/
theorem areNaturallyEquivalent_map (hX : ∀ I, SSet.Quasicategory (X.obj I))
    (hp : IsCoCartesianFibration (proj X)) {I J : Fin 1 → SimplexCategory} (φ : J ⟶ I)
    {F : (fibre (proj X) (NDelta.pt I) : SSet.{0}) ⟶ fibre (proj X) (NDelta.pt J)}
    (hF : IsAssociatedFunctor (proj X) (nerve.edgeMk (Quiver.Hom.op
      (show DeltaN.of.{0} J ⟶ DeltaN.of I from φ))) F) :
    AreNaturallyEquivalent F ((valueIso X I).inv ≫ X.map φ.op ≫ (valueIso X J).hom) :=
  hF.areNaturallyEquivalent hp rfl (isAssociatedFunctor_fibreTransport
    (F := (entries 1).op ⋙ X) (e := 𝟙 (nerve (DeltaN.{0} 1)ᵒᵖ))
    (Quiver.Hom.op (show DeltaN.of.{0} J ⟶ DeltaN.of I from φ)) (fun _ => hX _) _ rfl)

/-- **The tensor product of a monoidal infinity-category.** For `n = 1` the tensor products of the
two projections are the tensor products of the relative nerve. -/
theorem isMonoidalProduct_iff [IsEnMonoidalDiagram X]
    (T : (deltaUnderlying 1 (proj X) : SSet.{0}) ⊗ (deltaUnderlying 1 (proj X) : SSet.{0}) ⟶
      (deltaUnderlying 1 (proj X) : SSet.{0})) :
    IsMonoidalProduct (proj X) T ↔ IsBinaryTensorProduct X 0 (fst _ _) (snd _ _)
      (((underlyingIso X).hom ⊗ₘ (underlyingIso X).hom) ≫ T ≫ (underlyingIso X).inv) := by
  have hX : ∀ I, SSet.Quasicategory (X.obj I) := fun I => (IsEnMonoidalDiagram.segal I.unop).1
  have hm : IsDeltaMonoidal 1 (proj X) := (isDeltaMonoidal_relativeNerve_iff X hX).2 inferInstance
  have hp := hm.isCoCartesianFibration
  have := hp.1
  let e := underlyingIso X
  have key (T) (h : IsMonoidalProduct (proj X) T) (I : Fin 1 → SimplexCategory)
      (hI : I = fun _ => ⦋2⦌) : IsTensorProduct X I
        (fun c => if (c 0 : ℕ) = 0 then fst _ _ else snd _ _) ((e.hom ⊗ₘ e.hom) ≫ T ≫ e.inv) := by
    subst hI
    obtain ⟨-, F₀, F₁, D, G, h₀, h₁, hD, -, hG, hT⟩ := h
    obtain ⟨F, h₀, h₁, hT⟩ := exists_functor e (valueIso X fun _ => ⦋2⦌)
      (areNaturallyEquivalent_map hX hp (fun _ => SimplexCategory.mkOfSucc (0 : Fin 2)) h₀)
      (areNaturallyEquivalent_map hX hp (fun _ => SimplexCategory.mkOfSucc (1 : Fin 2)) h₁)
      (areNaturallyEquivalent_map hX hp (fun _ => SimplexCategory.δ 1) hD) hG hT
    refine ⟨F, fun c => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 2, c = fun _ => j :=
        ⟨c 0, funext fun k => congrArg c (Subsingleton.elim k 0)⟩
      fin_cases j
      · exact h₀
      · exact h₁
    · have hd : SimplexCategory.diag 2 = SimplexCategory.δ 1 := by decide
      exact (congrArg (fun d : ⦋1⦌ ⟶ ⦋2⦌ => AreNaturallyEquivalent
        (F ≫ X.map (Quiver.Hom.op fun _ => d)) _) hd).mpr hT
  have key' (T) (h : IsMonoidalProduct (proj X) T) : IsBinaryTensorProduct X 0 (fst _ _) (snd _ _)
      ((e.hom ⊗ₘ e.hom) ≫ T ≫ e.inv) := key T h _ (Function.update_eq_const_of_subsingleton _ _ _)
  refine ⟨key' T, fun h => ?_⟩
  obtain ⟨T', hT'⟩ := hm.exists_isMonoidalProduct
  refine FoundationalLemmas.MonoidalTensor.isMonoidalProduct_of_areNaturallyEquivalent hT' ?_
  have h' := ((areNaturallyEquivalent (key' T' hT') h fun _ =>
    areNaturallyEquivalent_refl _).comp_left (e.inv ⊗ₘ e.inv)).comp_right e.hom
  simpa using h'

end RelativeNerve

end Published3.EnTensorProductSanity
