/-
Tests for the products of central algebras and of centered bimodule categories.
-/
import Canon.PrTensor.CentralProduct
import Canon.PrTensor.Central.Sanity
import Canon.PrTensor.DeligneKelly.Sanity
import Canon.Lemmas.PrTensor.CenteredRegular
import Canon.Lemmas.PrTensor.CenteredTwist
import Canon.Lemmas.PrTensor.CenteringProductExt
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.ExternalProductRegular
import Canon.Lemmas.PrTensor.InflatedProduct
import Canon.Lemmas.PrTensor.ProductCentering
import Canon.Lemmas.PrTensor.RegularProductLaws
import Canon.Lemmas.PrTensor.RepUnitProduct
import Canon.Lemmas.PrTensor.VectProduct

/-!
# Tests for the products of central algebras and of centered bimodules

* The regular central algebra of a product `X ⊠ X'` of braided tensor categories is the
  product of the regular central algebras of `X` and `X'`, through the tensorator of the
  presentation.
* The isomorphisms between the central functors of a product cannot be rescaled, neither by one
  scalar nor object by object. Composed with an automorphism of the central functor of the
  product they give a product again exactly when this automorphism is monoidal at the unit and at
  the pairs of objects `(x ⊠ x', y ⊠ y')`.
* The condition on these isomorphisms at the unit objects follows from the others.
* The zero central algebra is not a product of two copies of the regular central algebra of
  the vector spaces.
* The central structure of a product at the objects `(x ⊠ x', y ⊠ y')` is determined by the
  central structures of the factors, and it is a condition of its own: two central algebras
  with the same tensor category and tensorators, of which only one is the product.
* The identity centered bimodule of a product of central algebras is the product of the
  identity centered bimodules, and no twist of it is; for the representations of a
  commutative group presented as the product of the vector spaces with themselves this is a
  computed example.
* The centered structure of a product of centered bimodules is determined by the factors: a
  twist of a product is the same product only when the twisting automorphism acts trivially
  on the objects `m ⊠ m'`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {X X' XX Y Y' YY : BrTensCat k}

/-- The pair `(x ⊠ x', y ⊠ y')` of objects of the products `XX` and `YY` made from the pairs
`p = (x, y)` and `p' = (x', y')`. -/
abbrev prodPair (PX : BrTensCat.Product X X' XX) (PY : BrTensCat.Product Y Y' YY)
    (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier) :
    XX.carrier × YY.bop.carrier :=
  (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))

namespace CentralAlg

variable {C : CentralAlg X Y} {C' : CentralAlg X' Y'} {PX : BrTensCat.Product X X' XX}
  {PY : BrTensCat.Product Y Y' YY} {E : CentralAlg XX YY}

/-! ### Products of central algebras -/

/-- The regular central algebra of `XX`, presented as `X ⊠ X'` by `PX`, as the product of
the regular central algebras of `X` and `X'`: the tensor category of `XX` is presented as
the product by `PX` itself, and the isomorphism of central functors is the inverse
tensorator `(x ⊗ y) ⊠ (x' ⊗ y') ≅ (x ⊠ x') ⊗ (y ⊠ y')` of `PX`. -/
noncomputable def Product.regular (PX : BrTensCat.Product X X' XX) :
    Product (PrTensorLemmas.regularCentralAlg X) (PrTensorLemmas.regularCentralAlg X') PX PX
      (PrTensorLemmas.regularCentralAlg XX) where
  toProduct := PrTensorLemmas.regularProduct PX
  centralIso := PrTensorLemmas.regularCentralIso PX
  centralIso_naturality := PrTensorLemmas.regularCentralIso_naturality PX
  centralIso_tensor := PrTensorLemmas.regularCentralIso_tensor PX
  centralIso_unit := PrTensorLemmas.regularCentralIso_unit PX
  centralIso_halfBraiding := PrTensorLemmas.regularCentralIso_halfBraiding PX

/-- The regular central algebra of a product of braided tensor categories is the product of
the regular central algebras of the factors: for every presentation `PX` of `XX` as
`X ⊠ X'` there is a presentation whose functor `(c, c') ↦ c ⊠ c'` is that of `PX` and whose
isomorphisms of central functors `(x ⊗ y) ⊠ (x' ⊗ y') ≅ (x ⊠ x') ⊗ (y ⊠ y')` are inverse to
the tensorator of `PX`. -/
theorem Product.exists_regular (PX : BrTensCat.Product X X' XX) :
    ∃ P : Product (PrTensorLemmas.regularCentralAlg X) (PrTensorLemmas.regularCentralAlg X')
        PX PX (PrTensorLemmas.regularCentralAlg XX),
      P.toProduct = PrTensorLemmas.regularProduct PX ∧ P.toProduct.functor = PX.functor ∧
        ∀ (p : X.carrier × X.bop.carrier) (p' : X'.carrier × X'.bop.carrier),
          HEq (P.centralIso p p').inv (μ PX.functor (p.1, p'.1) (p.2, p'.2)) :=
  ⟨Product.regular PX, rfl, rfl, fun _ _ => HEq.rfl⟩

/-- In a presentation of a central algebra `E`, with non-zero unit object, as a product of
central algebras, the isomorphisms between the central functors cannot be rescaled: the scalar
multiple `c • φ` of these isomorphisms, on the same presentation of the tensor category, is
again a presentation as a product exactly when `c = 1`. The compatibility with the unit objects
gives `c • u = u` for an isomorphism `u` out of the unit object of `E`. The equality of the
two families of morphisms is stated across the equality of the presentations of the tensor
category. -/
theorem Product.exists_smul_centralIso_iff (P : Product C C' PX PY E)
    (hE : ¬ Limits.IsZero (𝟙_ E.carrier)) (c : k) :
    (∃ P' : Product C C' PX PY E, P'.toProduct = P.toProduct ∧
      ∀ p p', HEq (P'.centralIso p p').hom (c • (P.centralIso p p').hom)) ↔ c = 1 := by
  constructor
  · rintro ⟨⟨T, φ, hn, ht, hu, hb⟩, hT, hφ⟩
    dsimp only at hT hφ
    subst hT
    have hφ' : ∀ p p', (φ p p').hom = c • (P.centralIso p p').hom := fun p p' =>
      eq_of_heq (hφ p p')
    have h1 := hu
    have h2 := P.centralIso_unit
    rw [hφ', Linear.comp_smul, Linear.comp_smul, h2] at h1
    let e : 𝟙_ E.carrier ≅ (E.functor.obj (PX.functor.obj (𝟙_ X.carrier, 𝟙_ X'.carrier),
        PY.functor.obj (𝟙_ Y.bop.carrier, 𝟙_ Y'.bop.carrier))).1 :=
      (Center.forget E.carrier).mapIso (Functor.Monoidal.εIso E.functor ≪≫
        E.functor.mapIso (Iso.prod (Functor.Monoidal.εIso PX.functor)
          (Functor.Monoidal.εIso PY.functor)))
    have h3 : c • e.hom = e.hom := h1
    by_contra hc
    have hc' : c - 1 ≠ 0 := sub_ne_zero.2 hc
    have h4 : (c - 1) • e.hom = 0 := by rw [sub_smul, one_smul, h3, sub_self]
    have h5 : e.hom = 0 := by
      calc e.hom = (c - 1)⁻¹ • (c - 1) • e.hom := by
            rw [smul_smul, inv_mul_cancel₀ hc', one_smul]
        _ = 0 := by rw [h4, smul_zero]
    refine hE ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
    rw [← e.hom_inv_id, h5, Limits.zero_comp]
  · rintro rfl
    exact ⟨P, rfl, fun p p' => heq_of_eq (one_smul k _).symm⟩

/-- The isomorphisms between the central functors cannot be rescaled object by object either:
when scalar multiples `c p p' • φ` of those of `P`, on the same presentation of the tensor
category, present `E` as the product again, the scalars at the source and at the target of a
pair of morphisms agree, unless the pair is sent to zero. This is the naturality of the
isomorphisms. -/
theorem Product.eq_of_smul_centralIso (P P' : Product C C' PX PY E)
    (hP : P'.toProduct = P.toProduct)
    (c : X.carrier × Y.bop.carrier → X'.carrier × Y'.bop.carrier → k)
    (hc : ∀ p p', HEq (P'.centralIso p p').hom (c p p' • (P.centralIso p p').hom))
    {p q : X.carrier × Y.bop.carrier} {p' q' : X'.carrier × Y'.bop.carrier} (f : p ⟶ q)
    (f' : p' ⟶ q')
    (hf : P.toProduct.functor.map (Prod.mkHom (C.functor.map f).f (C'.functor.map f').f) ≠ 0) :
    c p p' = c q q' := by
  obtain ⟨T, φ, hn, ht, hu, hb⟩ := P'
  dsimp only at hP hc
  subst hP
  have hφ : ∀ p p', (φ p p').hom = c p p' • (P.centralIso p p').hom := fun p p' =>
    eq_of_heq (hc p p')
  have h := hn f f'
  rw [hφ, hφ, Linear.comp_smul, Linear.smul_comp, ← P.centralIso_naturality f f'] at h
  by_contra hne
  refine hf ((cancel_mono (P.centralIso q q').hom).1 ?_)
  rw [Limits.zero_comp]
  have h1 := sub_eq_zero.2 h
  rw [← sub_smul] at h1
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 (Ne.symm hne))).1 h1

/-- For a presentation of the vector spaces as the product of two copies of themselves and a
scalar `c ≠ 1`, the multiple by `c` of the inverse tensorator does not present the regular
central algebra of the vector spaces as the product of two copies of itself. -/
theorem Product.not_exists_smul_regular_vect (k : Type u) [Field k]
    (PX : BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k) (BrTensCat.vect k)) {c : k}
    (hc : c ≠ 1) :
    ¬ ∃ P' : Product (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))
          (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)) PX PX
          (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)),
        P'.toProduct = (Product.regular PX).toProduct ∧
          ∀ p p', HEq (P'.centralIso p p').hom (c • ((Product.regular PX).centralIso p p').hom) :=
  fun h => hc ((Product.exists_smul_centralIso_iff (Product.regular PX)
    (PrTensorLemmas.not_isZero_tensorUnit_moduleCat k) c).1 h)

/-- The zero central algebra is not a product of two copies of the regular central algebra of
the vector spaces: the tensor product of vector spaces is cocontinuous and linear in each
variable and takes the value `k ⊗ k ≅ k`, so it does not factor through the zero category. -/
theorem Product.not_nonempty_zero_vect (k : Type u) [Field k]
    (PX PY : BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k) (BrTensCat.vect k)) :
    ¬ Nonempty (Product (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))
        (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)) PX PY
        (zero (BrTensCat.vect k) (BrTensCat.vect k))) := by
  rintro ⟨P⟩
  have hT :=
    (PrTensorLemmas.isDeligneKellyProduct_curry_tensor_moduleCat k).isCocontinuousBilinear
  have := (isPrTensor_moduleCat k).locallyPresentable
  obtain ⟨G, hG, ⟨e⟩⟩ := P.toProduct.isDeligneKellyProduct.exists_comp_iso k _ hT
  have hz : Limits.IsZero (G.obj (((Functor.curry.obj P.toProduct.functor).obj
      (𝟙_ (ModuleCat.{u} k))).obj (𝟙_ (ModuleCat.{u} k)))) :=
    PrTensorLemmas.isZero_of_additive_of_subsingleton_hom
      subsingleton_hom_moduleCat_punit G hG.1 _
  have e1 := (e.app (𝟙_ (ModuleCat.{u} k))).app (𝟙_ (ModuleCat.{u} k))
  exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
    ((hz.of_iso e1.symm).of_iso (λ_ _).symm)

/-- Composing the isomorphisms of central functors of a product with an automorphism `θ` of the
central functor of `E` gives a product again exactly when `θ` is monoidal at the unit and at the
pairs of objects `(x ⊠ x', y ⊠ y')`: the compatibility of these isomorphisms with the tensor
products is a condition of its own. -/
theorem Product.exists_centralIso_comp_iff (P : Product C C' PX PY E)
    (θ : E.functor ≅ E.functor) :
    (∃ P' : Product C C' PX PY E, P'.toProduct = P.toProduct ∧
      ∀ (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier),
        HEq (P'.centralIso p p').hom ((P.centralIso p p').hom ≫
          (θ.hom.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).f)) ↔
      ε E.functor ≫ θ.hom.app (𝟙_ (XX.carrier × YY.bop.carrier)) = ε E.functor ∧
        ∀ (p q : X.carrier × Y.bop.carrier) (p' q' : X'.carrier × Y'.bop.carrier),
          μ E.functor (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))
                (PX.functor.obj (q.1, q'.1), PY.functor.obj (q.2, q'.2)) ≫
              θ.hom.app ((PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) ⊗
                (PX.functor.obj (q.1, q'.1), PY.functor.obj (q.2, q'.2))) =
            (θ.hom.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) ⊗ₘ
                θ.hom.app (PX.functor.obj (q.1, q'.1), PY.functor.obj (q.2, q'.2))) ≫
              μ E.functor (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))
                (PX.functor.obj (q.1, q'.1), PY.functor.obj (q.2, q'.2)) := by
  have hn1 := congrArg Center.Hom.f (θ.hom.naturality
    (Prod.mkHom (ε PX.functor) (ε PY.functor) : (𝟙_ (XX.carrier × YY.bop.carrier)) ⟶ _))
  have hn2 := fun (p q : X.carrier × Y.bop.carrier) (p' q' : X'.carrier × Y'.bop.carrier) =>
    congrArg Center.Hom.f (θ.hom.naturality
      (Prod.mkHom (μ PX.functor (p.1, p'.1) (q.1, q'.1)) (μ PY.functor (p.2, p'.2) (q.2, q'.2)) :
        ((PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) ⊗
            (PX.functor.obj (q.1, q'.1), PY.functor.obj (q.2, q'.2)) :
          XX.carrier × YY.bop.carrier) ⟶ _))
  simp only [Center.comp_f] at hn1 hn2
  constructor
  · rintro ⟨⟨T, φ, hn, ht, hu, hb⟩, hT, hφ⟩
    dsimp only at hT hφ
    subst hT
    have hφ' := fun p p' => eq_of_heq (hφ p p')
    let u : E.functor.obj (𝟙_ (XX.carrier × YY.bop.carrier)) ≅
        E.functor.obj (PX.functor.obj (𝟙_ X.carrier, 𝟙_ X'.carrier),
          PY.functor.obj (𝟙_ Y.bop.carrier, 𝟙_ Y'.bop.carrier)) :=
      E.functor.mapIso (Iso.prod (Functor.Monoidal.εIso PX.functor)
        (Functor.Monoidal.εIso PY.functor))
    constructor
    · have key : ∀ {a c d e₁ e₂ : E.carrier} (l₁ : a ⟶ e₁) (l₂ : e₁ ⟶ e₂) (l₃ l₄ : e₂ ⟶ d)
          (e : a ⟶ c) (m : c ⟶ d) (θt : d ⟶ d) (θu : c ⟶ c), l₁ ≫ l₂ ≫ l₃ = e ≫ m →
            l₁ ≫ l₂ ≫ l₄ = e ≫ m → l₄ = l₃ ≫ θt → m ≫ θt = θu ≫ m → Mono m → e ≫ θu = e := by
        rintro a c d e₁ e₂ l₁ l₂ l₃ _ e m θt θu h h' rfl hm hmono
        refine (cancel_mono m).1 ?_
        calc (e ≫ θu) ≫ m = e ≫ m ≫ θt := by rw [hm, Category.assoc]
          _ = (l₁ ≫ l₂ ≫ l₃) ≫ θt := by rw [h, Category.assoc]
          _ = e ≫ m := by rw [← h']; simp only [Category.assoc]
      ext
      exact key _ _ _ _ _ _ _ _ P.centralIso_unit hu (hφ' _ _) hn1
        (inferInstanceAs (Mono ((Center.forget E.carrier).mapIso u).hom))
    · intro p q p' q'
      have key : ∀ {a b c d e₁ e₂ : E.carrier} (l₁ : a ⟶ e₁) (l₂ : e₁ ⟶ e₂) (l₃ l₄ : e₂ ⟶ d)
          (t t' : a ⟶ b) (m₁ : b ⟶ c) (m₂ : c ⟶ d) (θt : d ⟶ d) (θab : c ⟶ c) (θθ : b ⟶ b),
          l₁ ≫ l₂ ≫ l₃ = t ≫ m₁ ≫ m₂ → l₁ ≫ l₂ ≫ l₄ = t' ≫ m₁ ≫ m₂ → l₄ = l₃ ≫ θt →
            t' = t ≫ θθ → m₂ ≫ θt = θab ≫ m₂ → Epi t → Mono m₂ → m₁ ≫ θab = θθ ≫ m₁ := by
        rintro a b c d e₁ e₂ l₁ l₂ l₃ _ t _ m₁ m₂ θt θab θθ h h' rfl rfl hm hepi hmono
        refine (cancel_mono m₂).1 ((cancel_epi t).1 ?_)
        calc t ≫ (m₁ ≫ θab) ≫ m₂ = (t ≫ m₁ ≫ m₂) ≫ θt := by simp only [Category.assoc, hm]
          _ = l₁ ≫ l₂ ≫ l₃ ≫ θt := by rw [← h]; simp only [Category.assoc]
          _ = t ≫ (θθ ≫ m₁) ≫ m₂ := by rw [h']; simp only [Category.assoc]
      let w : E.functor.obj ((PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) ⊗
            (PX.functor.obj (q.1, q'.1), PY.functor.obj (q.2, q'.2))) ≅
          E.functor.obj (PX.functor.obj ((p.1, p'.1) ⊗ (q.1, q'.1)),
            PY.functor.obj ((p.2, p'.2) ⊗ (q.2, q'.2))) :=
        E.functor.mapIso (Iso.prod (Functor.Monoidal.μIso PX.functor (p.1, p'.1) (q.1, q'.1))
          (Functor.Monoidal.μIso PY.functor (p.2, p'.2) (q.2, q'.2)))
      ext
      refine key _ _ _ _ ((P.centralIso p p').hom ⊗ₘ (P.centralIso q q').hom) _ _ _ _ _ _
        (P.centralIso_tensor p q p' q') (ht p q p' q') (hφ' _ _) ?_ (hn2 p q p' q')
        (inferInstanceAs (Epi (P.centralIso p p' ⊗ᵢ P.centralIso q q').hom))
        (inferInstanceAs (Mono ((Center.forget E.carrier).mapIso w).hom))
      rw [hφ', hφ', Center.tensor_f, MonoidalCategory.tensorHom_comp_tensorHom]
  · rintro ⟨h0, h2⟩
    have h1 : ∀ a : XX.carrier × YY.bop.carrier,
        (θ.hom.app a).f ≫ (θ.inv.app a).f = 𝟙 (E.functor.obj a).1 := fun a => by
      rw [← Center.comp_f, Iso.hom_inv_id_app]
      rfl
    have h1' : ∀ a : XX.carrier × YY.bop.carrier,
        (θ.inv.app a).f ≫ (θ.hom.app a).f = 𝟙 (E.functor.obj a).1 := fun a => by
      rw [← Center.comp_f, Iso.inv_hom_id_app]
      rfl
    refine ⟨{ toProduct := P.toProduct
              centralIso := fun p p' =>
                { hom := (P.centralIso p p').hom ≫
                    (θ.hom.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).f
                  inv := (θ.inv.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).f ≫
                    (P.centralIso p p').inv
                  hom_inv_id := by
                    rw [Category.assoc, ← Category.assoc (θ.hom.app _).f, h1, Category.id_comp,
                      Iso.hom_inv_id]
                  inv_hom_id := by
                    rw [Category.assoc, Iso.inv_hom_id_assoc, h1'] }
              centralIso_naturality := ?_
              centralIso_tensor := ?_
              centralIso_unit := ?_
              centralIso_halfBraiding := ?_ }, rfl, fun p p' => HEq.rfl⟩
    · intro p q p' q' f f'
      have h := P.centralIso_naturality f f'
      have hθ := congrArg Center.Hom.f (θ.hom.naturality
        (Prod.mkHom (PX.functor.map (Prod.mkHom f.1 f'.1)) (PY.functor.map (Prod.mkHom f.2 f'.2)) :
          ((PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) :
            XX.carrier × YY.bop.carrier) ⟶
              (PX.functor.obj (q.1, q'.1), PY.functor.obj (q.2, q'.2))))
      simp only [Center.comp_f] at hθ
      dsimp only
      rw [Category.assoc, ← hθ, ← Category.assoc, h, Category.assoc]
    · intro p q p' q'
      have h := P.centralIso_tensor p q p' q'
      have hm := hn2 p q p' q'
      have ht := congrArg Center.Hom.f (h2 p q p' q')
      simp only [Center.comp_f, Center.tensor_f] at ht
      have key : ∀ {a b c d e₁ e₂ : E.carrier} (l₁ : a ⟶ e₁) (l₂ : e₁ ⟶ e₂) (l₃ : e₂ ⟶ d)
          (t : a ⟶ b) (m₁ : b ⟶ c) (m₂ : c ⟶ d) (θt : d ⟶ d) (θab : c ⟶ c) (θθ : b ⟶ b),
          l₁ ≫ l₂ ≫ l₃ = t ≫ m₁ ≫ m₂ → m₂ ≫ θt = θab ≫ m₂ → m₁ ≫ θab = θθ ≫ m₁ →
            l₁ ≫ l₂ ≫ l₃ ≫ θt = (t ≫ θθ) ≫ m₁ ≫ m₂ := by
        intro a b c d e₁ e₂ l₁ l₂ l₃ t m₁ m₂ θt θab θθ h hm ht
        calc l₁ ≫ l₂ ≫ l₃ ≫ θt = (l₁ ≫ l₂ ≫ l₃) ≫ θt := by simp only [Category.assoc]
          _ = t ≫ m₁ ≫ m₂ ≫ θt := by rw [h]; simp only [Category.assoc]
          _ = t ≫ (m₁ ≫ θab) ≫ m₂ := by rw [hm]; simp only [Category.assoc]
          _ = (t ≫ θθ) ≫ m₁ ≫ m₂ := by rw [ht]; simp only [Category.assoc]
      dsimp only
      rw [← MonoidalCategory.tensorHom_comp_tensorHom]
      exact key _ _ _ _ _ _ _ _ _ h hm ht
    · have h := P.centralIso_unit
      have ht := congrArg Center.Hom.f h0
      simp only [Center.comp_f] at ht
      have key : ∀ {a c d e₁ e₂ : E.carrier} (l₁ : a ⟶ e₁) (l₂ : e₁ ⟶ e₂) (l₃ : e₂ ⟶ d)
          (e : a ⟶ c) (m : c ⟶ d) (θt : d ⟶ d) (θu : c ⟶ c),
          l₁ ≫ l₂ ≫ l₃ = e ≫ m → m ≫ θt = θu ≫ m → e ≫ θu = e →
            l₁ ≫ l₂ ≫ l₃ ≫ θt = e ≫ m := by
        intro a c d e₁ e₂ l₁ l₂ l₃ e m θt θu h hm ht
        calc l₁ ≫ l₂ ≫ l₃ ≫ θt = (l₁ ≫ l₂ ≫ l₃) ≫ θt := by simp only [Category.assoc]
          _ = e ≫ m ≫ θt := by rw [h]; simp only [Category.assoc]
          _ = (e ≫ θu) ≫ m := by rw [hm]; simp only [Category.assoc]
          _ = e ≫ m := by rw [ht]
      dsimp only
      exact key _ _ _ _ _ _ _ h hn1 ht
    · intro p p' c c'
      have h := P.centralIso_halfBraiding p p' c c'
      have hc := (θ.hom.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).comm
        (P.toProduct.functor.obj (c, c'))
      dsimp only
      rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hc, ← Category.assoc, h,
        MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]

/-- The isomorphisms of central functors of a product are determined up to the monoidal
automorphisms of the central functor of `E`: composing them with such an automorphism gives a
product again. -/
theorem Product.exists_centralIso_comp (P : Product C C' PX PY E) (θ : E.functor ≅ E.functor)
    [NatTrans.IsMonoidal θ.hom] :
    ∃ P' : Product C C' PX PY E, P'.toProduct = P.toProduct ∧
      ∀ (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier),
        HEq (P'.centralIso p p').hom ((P.centralIso p p').hom ≫
          (θ.hom.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).f) :=
  (P.exists_centralIso_comp_iff θ).2
    ⟨NatTrans.IsMonoidal.unit, fun _ _ _ _ => NatTrans.IsMonoidal.tensor _ _⟩

/-- An isomorphism of monoids preserves the unit as soon as it preserves the multiplication. -/
theorem unit_comp_eq_of_mul {D : Type*} [Category D] [MonoidalCategory D] {a b : D} (φ : a ≅ b)
    {ea : 𝟙_ D ⟶ a} {eb : 𝟙_ D ⟶ b} {ma : a ⊗ a ⟶ a} {mb : b ⊗ b ⟶ b}
    (hφ : ma ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫ mb) (ha : (ea ▷ a) ≫ ma = (λ_ a).hom)
    (hb : (b ◁ eb) ≫ mb = (ρ_ b).hom) : ea ≫ φ.hom = eb := by
  have h1 : (ea ⊗ₘ (eb ≫ φ.inv)) ≫ ma ≫ φ.hom = (λ_ (𝟙_ D)).hom ≫ eb := by
    rw [tensorHom_def', Category.assoc, reassoc_of% ha, leftUnitor_naturality_assoc]
    simp
  have h2 : (ea ⊗ₘ (eb ≫ φ.inv)) ≫ ma ≫ φ.hom = (ρ_ (𝟙_ D)).hom ≫ ea ≫ φ.hom := by
    rw [hφ, tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      MonoidalCategory.tensorHom_def, Category.assoc, hb, rightUnitor_naturality]
  rw [h1, unitors_equal] at h2
  exact ((cancel_epi _).1 h2).symm

/-- The compatibility of the isomorphisms of central functors with the unit objects, asked of a
product of central algebras, follows from their naturality and their compatibility with the tensor
products. -/
theorem Product.centralIso_unit_of_tensor
    (T : TensCat.Product C.toTensCat C'.toTensCat E.toTensCat)
    (φ : ∀ (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier),
      T.functor.obj ((C.functor.obj p).1, (C'.functor.obj p').1) ≅
        (E.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).1)
    (hn : ∀ {p q : X.carrier × Y.bop.carrier} {p' q' : X'.carrier × Y'.bop.carrier} (f : p ⟶ q)
      (f' : p' ⟶ q'),
      T.functor.map (Prod.mkHom (C.functor.map f).f (C'.functor.map f').f) ≫ (φ q q').hom =
        (φ p p').hom ≫ (E.functor.map (Prod.mkHom (PX.functor.map (Prod.mkHom f.1 f'.1))
          (PY.functor.map (Prod.mkHom f.2 f'.2)))).f)
    (ht : ∀ (p q : X.carrier × Y.bop.carrier) (p' q' : X'.carrier × Y'.bop.carrier),
      μ T.functor ((C.functor.obj p).1, (C'.functor.obj p').1)
            ((C.functor.obj q).1, (C'.functor.obj q').1) ≫
          T.functor.map (Prod.mkHom (μ C.functor p q).f (μ C'.functor p' q').f) ≫
            (φ (p ⊗ q) (p' ⊗ q')).hom =
        ((φ p p').hom ⊗ₘ (φ q q').hom) ≫
          (μ E.functor (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))
              (PX.functor.obj (q.1, q'.1), PY.functor.obj (q.2, q'.2))).f ≫
            (E.functor.map (Prod.mkHom (μ PX.functor (p.1, p'.1) (q.1, q'.1))
              (μ PY.functor (p.2, p'.2) (q.2, q'.2)))).f) :
    ε T.functor ≫
        T.functor.map (Prod.mkHom (ε C.functor).f (ε C'.functor).f) ≫
          (φ (𝟙_ (X.carrier × Y.bop.carrier)) (𝟙_ (X'.carrier × Y'.bop.carrier))).hom =
      (ε E.functor).f ≫ (E.functor.map (Prod.mkHom (ε PX.functor) (ε PY.functor))).f := by
  -- both sides of `φ` at the unit are monoids, as values of monoidal functors `FA` and `FB`
  let FA : (X.carrier × Y.bop.carrier) × (X'.carrier × Y'.bop.carrier) ⥤ E.carrier :=
    (C.functor ⋙ Center.forget C.carrier).prod (C'.functor ⋙ Center.forget C'.carrier) ⋙ T.functor
  let FB : (X.carrier × X'.carrier) × (Y.bop.carrier × Y'.bop.carrier) ⥤ E.carrier :=
    (PX.functor.prod PY.functor) ⋙ E.functor ⋙ Center.forget E.carrier
  have hεA : ε FA = ε T.functor ≫ T.functor.map (Prod.mkHom (ε C.functor).f (ε C'.functor).f) :=
    congrArg (ε T.functor ≫ ·) (congrArg T.functor.map
      (Prod.ext (Category.id_comp (ε C.functor).f) (Category.id_comp (ε C'.functor).f)))
  have hεB : ε FB =
      (ε E.functor).f ≫ (E.functor.map (Prod.mkHom (ε PX.functor) (ε PY.functor))).f :=
    congrArg (· ≫ (E.functor.map (Prod.mkHom (ε PX.functor) (ε PY.functor))).f)
      (Category.id_comp (ε E.functor).f)
  have hμA : μ FA (𝟙_ _) (𝟙_ _) =
      μ T.functor ((C.functor.obj (𝟙_ _)).1, (C'.functor.obj (𝟙_ _)).1)
          ((C.functor.obj (𝟙_ _)).1, (C'.functor.obj (𝟙_ _)).1) ≫
        T.functor.map (Prod.mkHom (μ C.functor (𝟙_ _) (𝟙_ _)).f (μ C'.functor (𝟙_ _) (𝟙_ _)).f) :=
    congrArg (μ T.functor _ _ ≫ ·) (congrArg T.functor.map
      (Prod.ext (Category.id_comp _) (Category.id_comp _)))
  have hμB : μ FB (𝟙_ _) (𝟙_ _) =
      (μ E.functor (PX.functor.obj (𝟙_ _), PY.functor.obj (𝟙_ _))
          (PX.functor.obj (𝟙_ _), PY.functor.obj (𝟙_ _))).f ≫
        (E.functor.map (Prod.mkHom (μ PX.functor (𝟙_ _) (𝟙_ _)) (μ PY.functor (𝟙_ _) (𝟙_ _)))).f :=
    congrArg (· ≫ (E.functor.map (Prod.mkHom (μ PX.functor _ _) (μ PY.functor _ _))).f)
      (Category.id_comp _)
  have h := unit_comp_eq_of_mul (φ (𝟙_ _) (𝟙_ _)) (ea := ε FA) (eb := ε FB)
    (ma := μ FA (𝟙_ _) (𝟙_ _) ≫ FA.map (λ_ (𝟙_ _)).hom)
    (mb := μ FB (𝟙_ _) (𝟙_ _) ≫ FB.map (ρ_ (𝟙_ _)).hom) ?_
    (Functor.LaxMonoidal.left_unitality FA (𝟙_ _)).symm
    (Functor.LaxMonoidal.right_unitality FB (𝟙_ _)).symm
  · rw [hεA, hεB] at h
    exact (Category.assoc _ _ _).symm.trans h
  · have key {a b c d e f g : E.carrier} {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ d} {w : d ⟶ e}
        {w' : c ⟶ f} {m₃ : f ⟶ e} {s : a ⟶ g} {m : g ⟶ f} (h₁ : z ≫ w = w' ≫ m₃)
        (h₂ : x ≫ y ≫ w' = s ≫ m) : ((x ≫ y) ≫ z) ≫ w = s ≫ m ≫ m₃ := by
      rw [Category.assoc, h₁, Category.assoc, reassoc_of% h₂]
    rw [hμA, hμB, ← unitors_equal]
    exact key (hn (λ_ (𝟙_ (X.carrier × Y.bop.carrier))).hom
      (λ_ (𝟙_ (X'.carrier × Y'.bop.carrier))).hom) (ht (𝟙_ _) (𝟙_ _) (𝟙_ _) (𝟙_ _))

/-- The central structure of a product is determined on the objects `c ⊠ c'`: two
half-braidings of an object of a product of central algebras that agree on all objects
`c ⊠ c'` are equal. -/
theorem Product.halfBraiding_ext (P : Product C C' PX PY E) {x : E.carrier}
    (b b' : HalfBraiding x)
    (h : ∀ (c : C.carrier) (c' : C'.carrier),
      (b.β (P.toProduct.functor.obj (c, c'))).hom =
        (b'.β (P.toProduct.functor.obj (c, c'))).hom) :
    b = b' := by
  have : IsLocallyPresentable.{u} E.carrier := E.toTensCat.isPrTensor.locallyPresentable
  have hT := E.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
  let θ : tensorLeft x ⟶ tensorRight x :=
    { app := fun U => (b.β U).hom
      naturality := fun _ _ f => b.naturality f }
  let θ' : tensorLeft x ⟶ tensorRight x :=
    { app := fun U => (b'.β U).hom
      naturality := fun _ _ f => b'.naturality f }
  have e : θ = θ' :=
    P.toProduct.isDeligneKellyProduct.natTrans_ext (hT.1 x) (hT.2 x) (γ := θ) (γ' := θ') h
  obtain ⟨β, m, n⟩ := b
  obtain ⟨β', m', n'⟩ := b'
  have hβ : β = β' := funext fun U => Iso.ext (congrArg (fun τ => τ.app U) e)
  subst hβ
  rfl

/-- The pair of the half-braidings of `F_C (x, y)` with `c` and of `F_C' (x', y')` with `c'`,
carried to the product: a morphism from `(F_C (x, y) ⊠ F_C' (x', y')) ⊗ (c ⊠ c')` to
`(c ⊠ c') ⊗ F_E (x ⊠ x', y ⊠ y')`, through the tensorators of the presentation and the
isomorphism of central functors. -/
noncomputable abbrev Product.pairHalfBraiding (P : Product C C' PX PY E)
    (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier) (c : C.carrier)
    (c' : C'.carrier) :
    P.toProduct.functor.obj ((C.functor.obj p).1, (C'.functor.obj p').1) ⊗
        P.toProduct.functor.obj (c, c') ⟶
      P.toProduct.functor.obj (c, c') ⊗
        (E.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).1 :=
  μ P.toProduct.functor ((C.functor.obj p).1, (C'.functor.obj p').1) (c, c') ≫
    P.toProduct.functor.map
        (Prod.mkHom ((C.functor.obj p).2.β c).hom ((C'.functor.obj p').2.β c').hom) ≫
      δ P.toProduct.functor (c, c') ((C.functor.obj p).1, (C'.functor.obj p').1) ≫
        (P.toProduct.functor.obj (c, c') ◁ (P.centralIso p p').hom)

/-- The central structure of a product of central algebras is determined by those of the
factors: the half-braiding of `F_E (x ⊠ x', y ⊠ y')` is the only half-braiding of this object
that is, on the objects `c ⊠ c'`, the pair of the half-braidings of `F_C (x, y)` with `c` and
of `F_C' (x', y')` with `c'`. -/
theorem Product.halfBraiding_eq_iff (P : Product C C' PX PY E) (p : X.carrier × Y.bop.carrier)
    (p' : X'.carrier × Y'.bop.carrier) (b : HalfBraiding (E.functor.obj (prodPair PX PY p p')).1) :
    b = (E.functor.obj (prodPair PX PY p p')).2 ↔
      ∀ (c : C.carrier) (c' : C'.carrier),
        ((P.centralIso p p').hom ▷ P.toProduct.functor.obj (c, c')) ≫
            (b.β (P.toProduct.functor.obj (c, c'))).hom =
          P.pairHalfBraiding p p' c c' := by
  constructor
  · rintro rfl c c'
    exact P.centralIso_halfBraiding p p' c c'
  · intro h
    refine P.halfBraiding_ext _ _ fun c c' => ?_
    exact (cancel_epi ((P.centralIso p p').hom ▷ P.toProduct.functor.obj (c, c'))).1
      ((h c c').trans (P.centralIso_halfBraiding p p' c c').symm)

/-- The central structure of a product is a condition of its own: the representations of
the Klein four-group form a central algebra over the representations of the group of signs
with the half-braidings of the flip and with those of the twisted braiding, on the same
tensor category with the same tensorators. The functor `(V, x) ↦ V ⊗ x` and its inverse
tensorators, which are natural and compatible with the monoidal structures, do not present
the second as the product of the regular central algebra of the vector spaces and the
first. -/
theorem Product.not_exists_inflTrivProduct (k : Type u) [Field k] [NeZero (2 : k)] :
    ¬ ∃ P : Product (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))
          (PrTensorLemmas.inflFlipCentralAlg k) (PrTensorLemmas.repUnitProduct k ℤˣ)
          (PrTensorLemmas.repUnitProduct k ℤˣ) (PrTensorLemmas.inflKleinCentralAlg k),
        P.toProduct = PrTensorLemmas.inflTrivProduct k ∧
          ∀ p p', HEq (P.centralIso p p') (PrTensorLemmas.inflCentralIso k p p') := by
  rintro ⟨⟨T, φ, hn, ht, hu, hb⟩, hT, hφ⟩
  dsimp only at hT hφ
  subst hT
  have hφ' : φ = PrTensorLemmas.inflCentralIso k := funext fun p => funext fun p' =>
    eq_of_heq (hφ p p')
  subst hφ'
  exact PrTensorLemmas.not_inflCentralIso_halfBraiding k hb

end CentralAlg

namespace CenteredBimod

attribute [local instance] PrTensorLemmas.isMonoidal_centralAut

variable {C : CentralAlg X Y} {C' : CentralAlg X' Y'} {PX : BrTensCat.Product X X' XX}
  {PY : BrTensCat.Product Y Y' YY} {CC : CentralAlg XX YY}

/-! ### Products of centered bimodules -/

/-- The identity centered bimodule category of a product `CC` of central algebras `C` and
`C'`, presented by `PC`, as the product of the identity centered bimodule categories of `C`
and `C'`: the underlying presentation is the product of the regular bimodule categories, and
the condition on the centered structures is the compatibility of `PC` with the
half-braidings. -/
def Product.regular (PC : CentralAlg.Product C C' PX PY CC) :
    Product (CenteredBimod.regular C) (CenteredBimod.regular C') PC PC
      (CenteredBimod.regular CC) where
  toExternalProduct := BimodCatB.ExternalProduct.regular PC.toProduct
  centering_eq p p' (m : C.carrier) (m' : C'.carrier) :=
    PrTensorLemmas.eq_of_whiskerRight_hom_comp_eq PC.toProduct.functor
      (a := ((C.functor.obj p).1 ⊗ m, (C'.functor.obj p').1 ⊗ m'))
      (b := (m ⊗ (C.functor.obj p).1, m' ⊗ (C'.functor.obj p').1))
      (PC.centralIso p p') _ _ _ _ _ (PC.centralIso_halfBraiding p p' m m')

/-- The identity centered bimodule of a product of central algebras is the product of the
identity centered bimodules of the factors, through the product of the regular bimodules,
whose functor `(m, m') ↦ m ⊠ m'` is that of the presentation of the tensor category. -/
theorem Product.exists_regular (PC : CentralAlg.Product C C' PX PY CC) :
    ∃ P : Product (CenteredBimod.regular C) (CenteredBimod.regular C') PC PC
        (CenteredBimod.regular CC),
      P.toExternalProduct = BimodCatB.ExternalProduct.regular PC.toProduct ∧
        P.toExternalProduct.functor = Functor.curry.obj PC.toProduct.functor :=
  ⟨Product.regular PC, rfl, rfl⟩

/-- The product of the regular bimodules presents the twist by `θ` of the identity centered
bimodule of `CC` as the product of the identity centered bimodules of `C` and `C'` exactly
when `θ` is the identity at all objects `(x ⊠ x', y ⊠ y')`: the centered structure of a
product is the one induced by the factors. -/
theorem Product.exists_regular_twist_iff (PC : CentralAlg.Product C C' PX PY CC)
    (θ : CC.functor ≅ CC.functor) [NatTrans.IsMonoidal θ.hom] :
    (∃ P : Product (CenteredBimod.regular C) (CenteredBimod.regular C') PC PC
          ((CenteredBimod.regular CC).twist θ),
        P.toExternalProduct = BimodCatB.ExternalProduct.regular PC.toProduct) ↔
      ∀ (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier),
        θ.hom.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) =
          𝟙 (CC.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))) := by
  constructor
  · rintro ⟨⟨T, hT⟩, rfl⟩ p p'
    have h := hT p p' (𝟙_ C.carrier) (𝟙_ C'.carrier)
    have h' := (Product.regular PC).centering_eq p p' (𝟙_ C.carrier) (𝟙_ C'.carrier)
    have h1 : ((θ.hom.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).f ▷
          PC.toProduct.functor.obj (𝟙_ C.carrier, 𝟙_ C'.carrier)) ≫
        ((CC.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).2.β
          (PC.toProduct.functor.obj (𝟙_ C.carrier, 𝟙_ C'.carrier))).hom =
        ((CC.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).2.β
          (PC.toProduct.functor.obj (𝟙_ C.carrier, 𝟙_ C'.carrier))).hom :=
      h.trans h'.symm
    have h2 := (cancel_mono _).1 (h1.trans (Category.id_comp _).symm)
    ext
    exact PrTensorLemmas.eq_id_of_whiskerRight_eq_id _
      (Functor.Monoidal.εIso PC.toProduct.functor) h2
  · intro h
    refine ⟨⟨BimodCatB.ExternalProduct.regular PC.toProduct, fun p p' (m : C.carrier)
      (m' : C'.carrier) => ?_⟩, rfl⟩
    refine Eq.trans ?_ ((Product.regular PC).centering_eq p p' m m')
    have h1 : ((θ.hom.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).f ▷
          PC.toProduct.functor.obj (m, m')) ≫
        ((CC.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).2.β
          (PC.toProduct.functor.obj (m, m'))).hom =
        ((CC.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).2.β
          (PC.toProduct.functor.obj (m, m'))).hom := by
      rw [h p p']
      exact (congrArg (fun t => t ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans
        (Category.id_comp _)
    exact h1

/-- The morphism `F_CC (p ⊠ p') ⊙ₗ (m ⊠ m') ⟶ (m ⊠ m') ⊙ᵣ F_DD (p ⊠ p')` induced by the
centered structures of `M` and `M'` through a presentation `T` of the bimodule category of
`Q` as the product of those of `M` and `M'`: the isomorphisms of central functors of `PC`
and `PD`, the isomorphisms of the left and right actions of `T`, and the pair
`η_{p,m} ⊠ η_{p',m'}`. -/
noncomputable abbrev Product.inducedCentering {D : CentralAlg X Y} {D' : CentralAlg X' Y'}
    {DD : CentralAlg XX YY} {M : CenteredBimod C D} {M' : CenteredBimod C' D'}
    {PC : CentralAlg.Product C C' PX PY CC} {PD : CentralAlg.Product D D' PX PY DD}
    {Q : CenteredBimod CC DD}
    (T : BimodCatB.ExternalProduct M.toBimodCatB M'.toBimodCatB PC.toProduct PD.toProduct
      Q.toBimodCatB)
    (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier) (m : M.carrier)
    (m' : M'.carrier) :
    (CC.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).1 ⊙ₗ
        (T.functor.obj m).obj m' ⟶
      (T.functor.obj m).obj m' ⊙ᵣ
        (DD.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).1 :=
  ((PC.centralIso p p').inv ⊵ₗ (T.functor.obj m).obj m') ≫
    (T.leftIso (C.functor.obj p).1 (C'.functor.obj p').1 m m').inv ≫
      (T.functor.map (M.centering p m).hom).app ((C'.functor.obj p').1 ⊙ₗ m') ≫
        (T.functor.obj (m ⊙ᵣ (D.functor.obj p).1)).map (M'.centering p' m').hom ≫
          (T.rightIso m m' (D.functor.obj p).1 (D'.functor.obj p').1).hom ≫
            ((T.functor.obj m).obj m' ⊴ᵣ (PD.centralIso p p').hom)

/-- The centered structure of a product at a pair `(x ⊠ x', y ⊠ y')` is the only natural
extension of its values on the objects `m ⊠ m'`: a natural transformation from
`F_CC (x ⊠ x', y ⊠ y') ⊙ₗ -` to `- ⊙ᵣ F_DD (x ⊠ x', y ⊠ y')` on `Q` with the values induced
by the centered structures of `M` and `M'` on these objects is the centered structure of `Q`
at this pair. -/
theorem Product.natTrans_app_eq_centering {D : CentralAlg X Y} {D' : CentralAlg X' Y'}
    {DD : CentralAlg XX YY} {M : CenteredBimod C D} {M' : CenteredBimod C' D'}
    {PC : CentralAlg.Product C C' PX PY CC} {PD : CentralAlg.Product D D' PX PY DD}
    {Q : CenteredBimod CC DD} (P : Product M M' PC PD Q) (p : X.carrier × Y.bop.carrier)
    (p' : X'.carrier × Y'.bop.carrier)
    (ζ : (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
        (CC.functor.obj (prodPair PX PY p p')).1 ⟶
      (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
        (DD.functor.obj (prodPair PX PY p p')).1)
    (hζ : ∀ (m : M.carrier) (m' : M'.carrier),
      ζ.app ((P.toExternalProduct.functor.obj m).obj m') =
        Product.inducedCentering P.toExternalProduct p p' m m')
    (q : Q.carrier) : ζ.app q = (Q.centering (prodPair PX PY p p') q).hom := by
  have := Q.toBimodCatB.isLocallyPresentable
  let θ : (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
        (CC.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).1 ⟶
      (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
        (DD.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).1 :=
    { app := fun q =>
        (Q.centering (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) q).hom
      naturality := fun q q' g => by
        have h := Q.centering_naturality
          (𝟙 ((PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) :
            XX.carrier × YY.bop.carrier)) g
        simp only [CategoryTheory.Functor.map_id, Center.id_f, MonoidalLeftAction.id_actionHom,
          MonoidalRightAction.actionHom_id] at h
        exact h }
  have hθ : ζ = θ :=
    P.toExternalProduct.isDeligneKellyProduct.natTrans_ext (Q.toBimodCatB.leftAction_bilinear.1 _)
      (Q.toBimodCatB.rightAction_bilinear.1 _) fun m m' =>
        (hζ m m').trans (P.centering_eq p p' m m').symm
  exact congrArg (fun t => t.app q) hθ

/-- The product of centered bimodules is unique: two centered bimodules on the same bimodule
category that are products of `M` and `M'` through the same presentation of the underlying
bimodule category are equal. Their centered structures agree on the objects `m ⊠ m'` at the
pairs `(x ⊠ x', y ⊠ y')`, and these determine a centered structure. -/
theorem Product.eq_of_toExternalProduct_heq {D : CentralAlg X Y} {D' : CentralAlg X' Y'}
    {DD : CentralAlg XX YY} {M : CenteredBimod C D} {M' : CenteredBimod C' D'}
    {PC : CentralAlg.Product C C' PX PY CC} {PD : CentralAlg.Product D D' PX PY DD}
    {Q Q' : CenteredBimod CC DD} (P : Product M M' PC PD Q) (P' : Product M M' PC PD Q')
    (hQ : Q.toBimodCatB = Q'.toBimodCatB) (hP : HEq P.toExternalProduct P'.toExternalProduct) :
    Q = Q' := by
  obtain ⟨Z, η, hn, hl, hr, ht⟩ := Q
  obtain ⟨Z', η', hn', hl', hr', ht'⟩ := Q'
  dsimp only at hQ
  subst hQ
  obtain ⟨T, hT⟩ := P
  obtain ⟨T', hT'⟩ := P'
  dsimp only at hP hT hT'
  obtain rfl : T = T' := eq_of_heq hP
  have key : η = η' := by
    funext a q
    apply Iso.ext
    refine PrTensorLemmas.centering_hom_ext_of_product Z η η' PX PY hn hn'
      (fun x x' y y' q => ?_) a q
    let θ : (MonoidalLeftAction.curriedAction CC.carrier Z.carrier).obj
          (CC.functor.obj (PX.functor.obj (x, x'), PY.functor.obj (y, y'))).1 ⟶
        (MonoidalRightAction.curriedAction DD.carrier Z.carrier).obj
          (DD.functor.obj (PX.functor.obj (x, x'), PY.functor.obj (y, y'))).1 :=
      { app := fun q => (η (PX.functor.obj (x, x'), PY.functor.obj (y, y')) q).hom
        naturality := fun q q' g => by
          have h := hn (𝟙 ((PX.functor.obj (x, x'), PY.functor.obj (y, y')) :
            XX.carrier × YY.bop.carrier)) g
          simp only [CategoryTheory.Functor.map_id, Center.id_f, MonoidalLeftAction.id_actionHom,
            MonoidalRightAction.actionHom_id] at h
          exact h }
    exact Product.natTrans_app_eq_centering (Q := ⟨Z, η', hn', hl', hr', ht'⟩) ⟨T, hT'⟩
      (x, y) (x', y') θ (fun m m' => hT (x, y) (x', y') m m') q
  subst key
  rfl

/-- Among the centered structures on the regular bimodule of `CC`, only the identity centered
bimodule is the product of the identity centered bimodules of `C` and `C'` through the product
of the regular bimodules: the twist by `θ` is such a product exactly when `θ` is the
identity. -/
theorem Product.exists_regular_twist_iff_eq_refl (PC : CentralAlg.Product C C' PX PY CC)
    (θ : CC.functor ≅ CC.functor) [NatTrans.IsMonoidal θ.hom] :
    (∃ P : Product (CenteredBimod.regular C) (CenteredBimod.regular C') PC PC
          ((CenteredBimod.regular CC).twist θ),
        P.toExternalProduct = BimodCatB.ExternalProduct.regular PC.toProduct) ↔
      θ = Iso.refl CC.functor := by
  constructor
  · rintro ⟨P, hP⟩
    exact (regular_twist_eq_regular_iff CC θ).1
      (Product.eq_of_toExternalProduct_heq P (Product.regular PC) rfl (heq_of_eq hP))
  · intro h
    refine (Product.exists_regular_twist_iff PC θ).2 fun p p' => ?_
    rw [h]
    rfl

/-- A presentation of `Q` as the product of centered bimodules `M` and `M'` also presents the
twist of `Q` by a monoidal automorphism `θ` of the central functor of `CC` as their product
exactly when `θ` acts by the identity on the objects `m ⊠ m'` at all pairs
`(x ⊠ x', y ⊠ y')`: whatever the factors are, the centered structure of their product has no
freedom at these pairs. -/
theorem Product.exists_twist_iff {D : CentralAlg X Y} {D' : CentralAlg X' Y'}
    {DD : CentralAlg XX YY} {M : CenteredBimod C D} {M' : CenteredBimod C' D'}
    {PC : CentralAlg.Product C C' PX PY CC} {PD : CentralAlg.Product D D' PX PY DD}
    {Q : CenteredBimod CC DD} (P : Product M M' PC PD Q) (θ : CC.functor ≅ CC.functor)
    [NatTrans.IsMonoidal θ.hom] :
    (∃ P' : Product M M' PC PD (Q.twist θ), P'.toExternalProduct = P.toExternalProduct) ↔
      ∀ (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier) (m : M.carrier)
        (m' : M'.carrier),
        (θ.hom.app (prodPair PX PY p p')).f ⊵ₗ (P.toExternalProduct.functor.obj m).obj m' =
          𝟙 ((CC.functor.obj (prodPair PX PY p p')).1 ⊙ₗ
            (P.toExternalProduct.functor.obj m).obj m') := by
  constructor
  · rintro ⟨⟨T, hT⟩, rfl⟩ p p' m m'
    have h1 : ((θ.hom.app (prodPair PX PY p p')).f ⊵ₗ
          (P.toExternalProduct.functor.obj m).obj m') ≫
        (Q.centering (prodPair PX PY p p') ((P.toExternalProduct.functor.obj m).obj m')).hom =
        (Q.centering (prodPair PX PY p p') ((P.toExternalProduct.functor.obj m).obj m')).hom :=
      (hT p p' m m').trans (P.centering_eq p p' m m').symm
    exact (cancel_mono _).1 (h1.trans (Category.id_comp _).symm)
  · intro h
    refine ⟨⟨P.toExternalProduct, fun p p' m m' => ?_⟩, rfl⟩
    refine Eq.trans ?_ (P.centering_eq p p' m m')
    have h1 : ((θ.hom.app (prodPair PX PY p p')).f ⊵ₗ
          (P.toExternalProduct.functor.obj m).obj m') ≫
        (Q.centering (prodPair PX PY p p') ((P.toExternalProduct.functor.obj m).obj m')).hom =
        (Q.centering (prodPair PX PY p p') ((P.toExternalProduct.functor.obj m).obj m')).hom := by
      rw [h p p' m m']
      exact Category.id_comp _
    exact h1

/-- For the representations of a commutative group `G`, presented as the product of the
vector spaces with themselves by `(V, x) ↦ V ⊗ x`, the identity centered bimodule of the
representations is the product of the identity centered bimodules of the vector spaces and
of the representations. -/
theorem Product.nonempty_regular_repUnitProduct (k : Type u) [Field k] (G : Type)
    [CommGroup G] :
    Nonempty (Product
      (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))
      (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg
        (PrTensorLemmas.repBrTensCat k G)))
      (CentralAlg.Product.regular (PrTensorLemmas.repUnitProduct k G))
      (CentralAlg.Product.regular (PrTensorLemmas.repUnitProduct k G))
      (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg
        (PrTensorLemmas.repBrTensCat k G)))) :=
  ⟨Product.regular _⟩

/-- For the representations of a commutative group `G`, presented as the product of the
vector spaces with themselves by `(V, x) ↦ V ⊗ x`, and an element `g ≠ 1`, the product of the
regular bimodules does not present the twist by the action of `g` of the identity centered
bimodule as the product of the identity centered bimodules. -/
theorem Product.not_exists_regular_twist_centralAut (k : Type u) [Field k] {G : Type}
    [CommGroup G] {g : G} (hg : g ≠ 1) :
    ¬ ∃ P : Product (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))
          (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg
            (PrTensorLemmas.repBrTensCat k G)))
          (CentralAlg.Product.regular (PrTensorLemmas.repUnitProduct k G))
          (CentralAlg.Product.regular (PrTensorLemmas.repUnitProduct k G))
          ((CenteredBimod.regular (PrTensorLemmas.regularCentralAlg
            (PrTensorLemmas.repBrTensCat k G))).twist (PrTensorLemmas.centralAut k g)),
        P.toExternalProduct = BimodCatB.ExternalProduct.regular
          (CentralAlg.Product.regular (PrTensorLemmas.repUnitProduct k G)).toProduct := by
  rw [Product.exists_regular_twist_iff]
  intro h
  obtain ⟨p, p', hp⟩ := PrTensorLemmas.exists_centralAut_hom_app_repUnitProduct_f_ne_id k G hg
  exact hp (congrArg Center.Hom.f (h p p'))

end CenteredBimod

end PrTensor
