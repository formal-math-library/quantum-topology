import Canon.Lemmas.Links2.CentralRestriction.Forget
import Canon.Lemmas.Links2.CentralRestriction.ImageFunctor
import Canon.Lemmas.PrTensor.InflatedCentral
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.PrTensor.DeligneKelly.Sanity
import Canon.Published2.CentralRestriction.AlgFunctor
import Canon.Published2.ProductAlgebra

/-!
# Tests for monoidal functors of central algebras

* The isomorphisms of central functors respect the units.
* The forgetful functor from the representations of a monoid to the vector spaces is a functor of
  central algebras over the vector spaces, and so is the identity functor of a central algebra.
* The image of the action of a monoid element is a monoidal functor from the representations to the
  vector spaces, but for the monoid of natural numbers it does not preserve cokernels, and so it is
  not a functor of central algebras.
* The representations of the Klein four-group are in two ways a central algebra over those of the
  group of signs. The identity functor is not a functor from the first to the second.
* The product `A ⊠ Bᵇᵒᵖ`, as a central algebra, has a functor to every central algebra.
-/

namespace Published2.CentralRestriction.Tests

open CategoryTheory Limits MonoidalCategory PrTensor PrTensorLemmas
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

private theorem comp_eq_of_tensor {D : Type u} [Category.{v} D] [MonoidalCategory D]
    {x x' y y' : D} {a : x' ⟶ x ⊗ x} {b : y' ⟶ y ⊗ y} [IsIso a] {e : x ⟶ 𝟙_ D} {e' : y ⟶ 𝟙_ D}
    [IsIso e] {r : x' ⟶ x} {r' : y' ⟶ y} (hr : r = a ≫ x ◁ e ≫ (ρ_ x).hom)
    (hr' : r' = b ≫ y ◁ e' ≫ (ρ_ y).hom) (θ : x ≅ y) {θ' : x' ⟶ y'} (h : r ≫ θ.hom = θ' ≫ r')
    (h' : θ' ≫ b = a ≫ (θ.hom ⊗ₘ θ.hom)) : θ.hom ≫ e' = e := by
  refine (eq_of_whiskerLeft_eq (asIso e).symm _ _ ?_).symm
  rw [hr, hr', reassoc_of% h', Category.assoc, cancel_epi] at h
  rw [← cancel_mono (ρ_ x).hom, ← cancel_mono θ.hom]
  simp only [Category.assoc] at h ⊢
  rw [h, tensorHom_def', Category.assoc, ← whisker_exchange_assoc θ.hom e']
  simp

private theorem map_comp_rightUnitor {C : Type*} [Category C] [MonoidalCategory C] {D : Type*}
    [Category D] [MonoidalCategory D] (H : C ⥤ D) [H.Monoidal] {w u : C} (d : w ⟶ u ⊗ u)
    (n : u ⟶ 𝟙_ C) : H.map (d ≫ u ◁ n ≫ (ρ_ u).hom) =
      (H.map d ≫ δ H u u) ≫ H.obj u ◁ (H.map n ≫ η H) ≫ (ρ_ (H.obj u)).hom := by
  rw [H.map_comp, H.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_rightUnitor,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]

variable {k : Type u} [Field k] {A B : BrTensCat k} {C' C : CentralAlg A B}

/-- The isomorphism of central functors at the unit is that of the units: it is determined by the
structure maps of the functors. -/
theorem iso_unit (H : CentralAlgFunctor C' C) :
    H.iso.hom.app (𝟙_ _) ≫ (η C.functor).f = H.functor.map (η C'.functor).f ≫ η H.functor := by
  have h₁ := congrArg Center.Hom.f (Functor.Monoidal.map_rightUnitor C'.functor (𝟙_ _))
  have h₂ := congrArg Center.Hom.f (Functor.Monoidal.map_rightUnitor C.functor (𝟙_ _))
  have i₁ : IsIso (δ C'.functor (𝟙_ _) (𝟙_ _)).f :=
    inferInstanceAs (IsIso ((Center.forget _).map (δ C'.functor (𝟙_ _) (𝟙_ _))))
  have i₂ : IsIso (η C'.functor).f := inferInstanceAs (IsIso ((Center.forget _).map (η C'.functor)))
  have i₃ : IsIso (H.functor.map (δ C'.functor (𝟙_ _) (𝟙_ _)).f ≫ δ H.functor
      (C'.functor.obj (𝟙_ _)).1 (C'.functor.obj (𝟙_ _)).1) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ (H.functor.map_isIso _)
      (Functor.Monoidal.μIso H.functor _ _).isIso_inv
  have i₄ : IsIso (H.functor.map (η C'.functor).f ≫ η H.functor) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ (H.functor.map_isIso _)
      (Functor.Monoidal.εIso H.functor).isIso_inv
  refine comp_eq_of_tensor (r := H.functor.map (C'.functor.map (ρ_ (𝟙_ _)).hom).f)
    ?_ h₂ (H.iso.app _) (H.iso.hom.naturality _) (H.iso_tensor _ _)
  exact (congrArg H.functor.map h₁).trans (map_comp_rightUnitor H.functor _ _)

/-- The identity functor of a central algebra, with the identities of the central functor. -/
def idFunctor (C : CentralAlg A B) : CentralAlgFunctor C C where
  functor := 𝟭 C.carrier
  isCocontinuousLinear := isCocontinuousLinear_id k
  iso := Iso.refl _
  iso_tensor _ _ := (Category.id_comp _).trans
    ((Category.comp_id _).symm.trans (congrArg₂ (· ≫ ·) (Category.comp_id _).symm
      (id_tensorHom_id _ _).symm))
  iso_halfBraiding _ _ := (congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
    (whiskerLeft_id _ _)).trans ((Category.comp_id _).trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_whiskerRight _ _).symm)))

/-- The forgetful functor from the representations of a monoid `G` to the vector spaces is a functor
of central algebras over the vector spaces. -/
theorem exists_functor_eq_forget (k : Type u) [Field k] (G : Type) [Monoid G] :
    ∃ H : CentralAlgFunctor (repVectCentralAlg k G) (regularCentralAlg (BrTensCat.vect k)),
      H.functor = Action.forget (ModuleCat.{u} k) G :=
  ⟨forgetRep k G, rfl⟩

private theorem eq_zero_of_isCocontinuousLinear {k : Type u} [Field k] {G : Type} [CommMonoid G]
    {g : G} (h : IsCocontinuousLinear k (imageFunctor k g)) {V : Action (ModuleCat.{u} k) G}
    (hV : V.ρ (g * g) = 0) : V.ρ g = 0 := by
  have : (imageFunctor k g).Additive := h.1
  have : PreservesColimitsOfSize.{u, u} (imageFunctor k g) := h.2.2
  have : PreservesColimitsOfSize.{0, 0} (imageFunctor k g) :=
    preservesColimitsOfSize_shrink.{0, u, 0, u} _
  have isZero {W : Action (ModuleCat.{u} k) G} :
      IsZero ((imageFunctor k g).obj W) ↔ W.ρ g = 0 := by
    refine ModuleCat.isZero_iff_subsingleton.trans ⟨fun h => ModuleCat.hom_ext (LinearMap.ext
      fun x => congrArg Subtype.val (h.elim ⟨_, x, rfl⟩ 0)), fun h => ⟨?_⟩⟩
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    exact Subtype.ext ((congr(ModuleCat.Hom.hom $h x)).trans (congr(ModuleCat.Hom.hom $h y)).symm)
  let τ : V ⟶ V := ⟨V.ρ g, fun x =>
    (map_mul V.ρ g x).symm.trans ((congrArg V.ρ (mul_comm g x)).trans (map_mul V.ρ x g))⟩
  have hτ : (imageFunctor k g).map τ = 0 := by
    rw [← cancel_mono (imageι k g V), map_comp_imageι, zero_comp]
    ext ⟨_, x, rfl⟩
    exact congr(ModuleCat.Hom.hom $((map_mul V.ρ g g).symm.trans hV) x)
  have hC : (cokernel τ).ρ g = 0 := by
    have : Epi (cokernel.π τ).hom :=
      inferInstanceAs (Epi ((Action.forget _ G).map (cokernel.π τ)))
    rw [← cancel_epi (cokernel.π τ).hom, comp_zero]
    exact ((cokernel.π τ).comm g).symm.trans (congrArg Action.Hom.hom (cokernel.condition τ))
  exact isZero.1 ((isZero.2 hC).of_iso ((cokernelZeroIsoTarget.symm.trans
    (cokernel.mapIso _ _ (.refl _) (.refl _) (by simp [hτ]))).trans
      (PreservesCokernel.iso (imageFunctor k g) τ).symm))

/-- The image of the action of the generator, on representations of the monoid of natural numbers,
is monoidal and respects the central functors, but it is not a functor of central algebras: it does
not preserve cokernels. -/
theorem not_exists_functor_eq_image (k : Type u) [Field k] :
    ¬ ∃ H : CentralAlgFunctor (repVectCentralAlg k (Multiplicative ℕ))
        (regularCentralAlg (BrTensCat.vect k)),
      H.functor = imageFunctor k (Multiplicative.ofAdd 1) := by
  rintro ⟨H, h⟩
  let N : End (ModuleCat.of k (k × k)) := ModuleCat.ofHom (LinearMap.inl k k k ∘ₗ .snd k k k)
  have hN := eq_zero_of_isCocontinuousLinear (V := ⟨_, powersHom _ N⟩) (h ▸ H.isCocontinuousLinear)
    ((pow_two N).trans (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
  have h1 : N = 0 := (pow_one N).symm.trans hN
  exact one_ne_zero (congrArg Prod.fst congr(ModuleCat.Hom.hom $h1 (0, (1 : k))))

private theorem β_eq_braiding {E : Type u} [Category.{v} E] [MonoidalCategory E]
    [BraidedCategory E] (H : E ⥤ E) [H.Monoidal] (e : H ≅ 𝟭 E) [NatTrans.IsMonoidal e.hom] {x y : E}
    (b : HalfBraiding y) (i : H.obj x ≅ y)
    (h : ∀ c, (μ H x c ≫ H.map (β_ x c).hom ≫ δ H c x) ≫ H.obj c ◁ i.hom =
      i.hom ▷ H.obj c ≫ (b.β (H.obj c)).hom) (c : E) : (b.β c).hom = (β_ y c).hom := by
  have h₁ : μ H x c ≫ H.map (β_ x c).hom ≫ δ H c x = (β_ (H.obj x) (H.obj c)).hom := by
    have h₂ : μ H x c ≫ e.hom.app (x ⊗ c) = (e.hom.app x ⊗ₘ e.hom.app c) :=
      (NatTrans.IsMonoidal.tensor (τ := e.hom) x c).trans (Category.comp_id _)
    have h₃ : μ H c x ≫ e.hom.app (c ⊗ x) = (e.hom.app c ⊗ₘ e.hom.app x) :=
      (NatTrans.IsMonoidal.tensor (τ := e.hom) c x).trans (Category.comp_id _)
    have h₄ : H.map (β_ x c).hom ≫ e.hom.app (c ⊗ x) = e.hom.app (x ⊗ c) ≫ (β_ x c).hom :=
      e.hom.naturality _
    rw [← cancel_mono (e.hom.app c ⊗ₘ e.hom.app x)]
    refine Eq.trans ?_ (BraidedCategory.braiding_naturality (e.hom.app x) (e.hom.app c))
    rw [← h₂, ← h₃, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc, h₄, Category.assoc]
    rfl
  have h₅ := h c
  rw [h₁, ← BraidedCategory.braiding_naturality_left, cancel_epi] at h₅
  have n := b.naturality (e.hom.app c)
  rw [← h₅] at n
  exact (cancel_epi _).1 (n.trans (BraidedCategory.braiding_naturality_right y (e.hom.app c)).symm)

private theorem inflFlip_β (k : Type u) [Field k] (x y : Action (ModuleCat.{u} k) ℤˣ)
    (U : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :
    ((inflFlipHalfBraiding k x y).β U).hom =
      (β_ ((inflSnd k).obj x ⊗ (inflSnd k).obj y) U).hom := by
  rw [inflFlipHalfBraiding_β_hom, BraidedCategory.braiding_tensor_left_hom,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- The identity functor of the representations of the Klein four-group, with its identity tensor
structure, is not a functor of central algebras between the two central algebras over the
representations of the group of signs: their half-braidings differ. -/
theorem not_exists_iso_id (k : Type u) [Field k] [NeZero (2 : k)]
    (H : CentralAlgFunctor (inflFlipCentralAlg k) (inflKleinCentralAlg k)) :
    letI K : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ) ⥤ Action (ModuleCat.{u} k) (ℤˣ × ℤˣ) := H.functor
    letI : K.Monoidal := H.monoidal
    ¬ ∃ e : K ≅ 𝟭 _, NatTrans.IsMonoidal e.hom := by
  rintro ⟨e, he⟩
  let x : Action (ModuleCat.{u} k) ℤˣ := 𝟙_ _
  let y := charRep ((Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ))
  refine inflFlipHalfBraiding_β_hom_ne k x y (Iso.refl _) (Iso.refl _) ?_
  rw [inflFlip_β]
  let K : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ) ⥤ Action (ModuleCat.{u} k) (ℤˣ × ℤˣ) := H.functor
  let : K.Monoidal := H.monoidal
  exact (β_eq_braiding K e (inflKleinHalfBraiding k x y) (H.iso.app (x, y)) (fun c => Eq.trans
    (congrArg (fun t => (_ ≫ K.map t ≫ _) ≫ _) (inflFlip_β k x y c).symm)
    (H.iso_halfBraiding (x, y) c)) _).symm

/-! ### The product of the braided tensor categories -/

section Product

variable {X W E : Type*} [Category X] [MonoidalCategory X] [Category W] [MonoidalCategory W]
  [BraidedCategory W] [Category E] [MonoidalCategory E] (P : X ⥤ W) [P.Monoidal] (e : W ⥤ E)
  [e.Monoidal]

omit [MonoidalCategory W] [BraidedCategory W] [MonoidalCategory E] [e.Monoidal] in
private theorem comp_inv_eq {x x' : W} {y y' z : E} {u : x ⟶ x'} {u' : x' ⟶ x} (hu : u' ≫ u = 𝟙 _)
    {n : z ⟶ e.obj x} {n' : e.obj x ⟶ z} (hn : n' ≫ n = 𝟙 _) {φ : e.obj x' ⟶ y'} {ψ : z ⟶ y}
    {v : y ⟶ y'} {v' : y' ⟶ y} (hv : v ≫ v' = 𝟙 _) (h : (n ≫ e.map u) ≫ φ = ψ ≫ v) :
    φ ≫ v' = (e.map u' ≫ n') ≫ ψ := by
  rw [← Category.comp_id ψ, ← hv, ← reassoc_of% h, Category.assoc, reassoc_of% hn,
    ← Functor.map_comp_assoc, hu, CategoryTheory.Functor.map_id, Category.id_comp]

omit [BraidedCategory W] in
private theorem comm_aux {w₁ w₂ s t : W} {x₁ x₂ s' t' : E} {m₁ : w₁ ⊗ w₂ ⟶ s} {m₂ : w₂ ⊗ w₁ ⟶ t}
    {b : s ⟶ t} {c : w₁ ⊗ w₂ ⟶ w₂ ⊗ w₁} (hP : m₁ ≫ b = c ≫ m₂) {i₁ : e.obj w₁ ⟶ x₁}
    (i₂ : e.obj w₂ ≅ x₂) {m₁' : x₁ ⊗ x₂ ⟶ s'} (m₂' : x₂ ⊗ x₁ ≅ t')
    {b' : s' ⟶ t'} {c' : x₁ ⊗ x₂ ⟶ x₂ ⊗ x₁} (hF : m₁' ≫ b' = c' ≫ m₂'.hom) {i_s : e.obj s ⟶ s'}
    {i_t : e.obj t ⟶ t'} (n : e.map b ≫ i_t = i_s ≫ b')
    (t₁ : (μ e _ _ ≫ e.map m₁) ≫ i_s = (i₁ ⊗ₘ i₂.hom) ≫ m₁')
    (t₂ : (μ e _ _ ≫ e.map m₂) ≫ i_t = (i₂.hom ⊗ₘ i₁) ≫ m₂'.hom) {h : x₁ ⊗ e.obj w₂ ⟶ e.obj w₂ ⊗ x₁}
    (hn : x₁ ◁ i₂.hom ≫ c' = h ≫ i₂.hom ▷ x₁) :
    e.map c ≫ δ e w₂ w₁ ≫ e.obj w₂ ◁ i₁ = δ e w₁ w₂ ≫ i₁ ▷ e.obj w₂ ≫ h := by
  rw [← cancel_mono (i₂.hom ▷ x₁), ← cancel_mono m₂'.hom, ← cancel_epi (μ e w₁ w₂)]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, ← hn]
  rw [← tensorHom_def'_assoc, ← t₂, ← tensorHom_def_assoc, ← hF, ← reassoc_of% t₁, ← n]
  simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp_assoc, hP]

private theorem halfBraiding_pure {F : X ⥤ Center E} [F.Monoidal]
    {i : P ⋙ e ≅ F ⋙ Center.forget E}
    (t : ∀ p q, (μ e _ _ ≫ e.map (μ P p q)) ≫ i.hom.app (p ⊗ q) =
      (i.hom.app p ⊗ₘ i.hom.app q) ≫ (μ F p q).f) {p q : X} {b : p ⊗ q ⟶ q ⊗ p}
    (hP : μ P p q ≫ P.map b = (β_ (P.obj p) (P.obj q)).hom ≫ μ P q p)
    (hF : μ F p q ≫ F.map b = (β_ (F.obj p) (F.obj q)).hom ≫ μ F q p) :
    e.map (β_ (P.obj p) (P.obj q)).hom ≫ δ e _ _ ≫ e.obj (P.obj q) ◁ i.hom.app p =
      δ e _ _ ≫ i.hom.app p ▷ e.obj (P.obj q) ≫ ((F.obj p).2.β (e.obj (P.obj q))).hom :=
  comm_aux e hP (i.app q) ((Center.forget E).mapIso (Functor.Monoidal.μIso F q p))
    (congrArg Center.Hom.f hF) (i.hom.naturality b) (t p q) (t q p)
    ((F.obj p).2.naturality (i.hom.app q))

private theorem map_braiding_naturality {w x y : W} {z : E} (i : e.obj w ⟶ z) (f : x ⟶ y) :
    e.map (w ◁ f) ≫ e.map (β_ w y).hom ≫ δ e y w ≫ e.obj y ◁ i =
      (e.map (β_ w x).hom ≫ δ e x w ≫ e.obj x ◁ i) ≫ e.map f ▷ z := by
  rw [← e.map_comp_assoc, BraidedCategory.braiding_naturality_right, e.map_comp_assoc,
    ← δ_natural_left_assoc]
  simp only [Category.assoc, whisker_exchange]

omit [BraidedCategory W] in
private theorem halfBraiding_naturality {w x y : W} {z : E} (h : HalfBraiding z) (i : e.obj w ⟶ z)
    (f : x ⟶ y) : e.map (w ◁ f) ≫ δ e w y ≫ i ▷ e.obj y ≫ (h.β (e.obj y)).hom =
      (δ e w x ≫ i ▷ e.obj x ≫ (h.β (e.obj x)).hom) ≫ e.map f ▷ z := by
  rw [← δ_natural_right_assoc, whisker_exchange_assoc, h.naturality]
  simp only [Category.assoc]

end Product

/-- The product `A ⊠ Bᵇᵒᵖ` has a functor to every central algebra: the cocontinuous extension of the
central functor. -/
theorem nonempty_functor_of_product {W : BrTensCat k} (P : BrTensCat.Product A B.bop W)
    (C : CentralAlg A B) : Nonempty (CentralAlgFunctor (ProductAlgebra.centralAlg P) C) := by
  have := C.toTensCat.isPrTensor.locallyPresentable
  obtain ⟨e, he, ⟨j⟩⟩ :=
    IsDeligneKellyProduct.exists_comp_iso k P.isDeligneKellyProduct _ C.isCocontinuousBilinear
  have hc : (Functor.curry : (A.carrier × B.bop.carrier ⥤ C.carrier) ⥤ _).FullyFaithful :=
    Functor.currying.symm.fullyFaithfulFunctor
  let i : P.functor ⋙ e ≅ C.functor ⋙ Center.forget C.carrier := hc.preimageIso j
  obtain ⟨hm, hi⟩ := PrTensorLemmas.exists_monoidal_isMonoidal k P.functor
    (C.functor ⋙ Center.forget C.carrier) P.isDeligneKellyProduct W.isPrTensor
    C.toTensCat.isPrTensor he i
  have t (p q : A.carrier × B.bop.carrier) : (μ e _ _ ≫ e.map (μ P.functor p q)) ≫
      i.hom.app (p ⊗ q) = (i.hom.app p ⊗ₘ i.hom.app q) ≫ (μ C.functor p q).f :=
    (hi.tensor p q).trans (congrArg _ (Category.id_comp _))
  refine ⟨{
    functor := e
    isCocontinuousLinear := he
    monoidal := hm
    iso := i
    iso_tensor := fun p q => comp_inv_eq e
      (congrArg Center.Hom.f (Functor.Monoidal.δ_μ (ProductAlgebra.centralAlg P).functor p q))
      (Functor.Monoidal.δ_μ e _ _)
      (congrArg Center.Hom.f (Functor.Monoidal.μ_δ C.functor p q))
      ((congrArg (fun f => (μ e _ _ ≫ e.map f) ≫ i.hom.app (p ⊗ q)) (Category.id_comp _)).trans
        (t p q))
    iso_halfBraiding := fun p c => ?_ }⟩
  have h := PrTensorLemmas.eq_of_eq_on_pureTensors k P.isDeligneKellyProduct
    (G := tensorLeft (P.functor.obj p) ⋙ e) (G' := e ⋙ tensorRight (C.functor.obj p).1)
    ((W.isPrTensor.isCocontinuousBilinear_curriedTensor.1 _).comp k he)
    (he.comp k (C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 _))
    (fun c => e.map (β_ (P.functor.obj p) c).hom ≫ δ e c (P.functor.obj p) ≫
      e.obj c ◁ i.hom.app p)
    (fun c => δ e (P.functor.obj p) c ≫ i.hom.app p ▷ e.obj c ≫
      ((C.functor.obj p).2.β (e.obj c)).hom)
    (map_braiding_naturality e _) (halfBraiding_naturality e _ _)
    (fun q => halfBraiding_pure P.functor e t (P.isProdBraided p.1 q.1 p.2 q.2)
      (C.isProdBraided p.1 q.1 p.2 q.2)) c
  exact (Category.assoc _ _ _).trans ((congrArg _ (Category.assoc _ _ _)).trans
    ((congrArg (μ e (P.functor.obj p) c ≫ ·) h).trans (Functor.Monoidal.μ_δ_assoc e _ _ _)))

end Published2.CentralRestriction.Tests
