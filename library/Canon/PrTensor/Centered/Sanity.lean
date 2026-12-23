/-
Tests for centered bimodule categories, centered bimodule functors and composites of
centered bimodule categories.
-/
import Canon.PrTensor.Centered
import Canon.Lemmas.PrTensor.CenteredAdjunction
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.CenteredInflated
import Canon.Lemmas.PrTensor.CenteredTwist
import Canon.Lemmas.PrTensor.CenteredRegular
import Canon.Lemmas.PrTensor.CenteredTensor
import Canon.Lemmas.PrTensor.CenteredTensorLeft
import Canon.Lemmas.PrTensor.CenteredTensorRight
import Canon.Lemmas.PrTensor.CenteredUnit
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.PrTensor.Cells.Sanity
import Canon.PrTensor.Central.Sanity
import Canon.PrTensor.IndCompletion
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Tests for centered bimodules

* The regular centered bimodule of a central algebra has the half-braidings of the central
  structure as centered structure; twisting a centered structure by a monoidal automorphism
  of the central functor gives further centered structures on the same bimodule.
* A scalar multiple `c • β` of the half-braidings is a centered structure on the regular
  bimodule only for `c = 1`: the third axiom forces `c = c * c`.
* The composite in which the two acting pairs cross differs from the centered structure of
  their tensor product by the double braiding. With the third diagram as the source draws it,
  the definition is the same for symmetric `A` and `B`, and the identity bimodule of the Klein
  four-group representations with a braiding that is not symmetric would be no example.
* A morphism of centered bimodules is determined by its bimodule functor; the identity
  functor is a morphism from a centered bimodule to a twisted one exactly when the twist
  acts trivially; tensoring with an object is a morphism of the regular centered bimodule
  exactly when the object is transparent.
* The 2-morphisms of the bicategory of centered bimodules are the bimodule transformations,
  with identities, composites and whiskerings computed on components; the scalar multiples
  of the identity are 2-morphisms, so not every 2-morphism is invertible, and a natural
  transformation of the underlying functors need not be a 2-morphism.
* An adjunction in the bicategory is an adjunction of the underlying functors with bimodule
  transformations for unit and counit; identities and zero functors are adjoint to
  themselves, a functor with a right adjoint preserves compact objects, and over the vector
  spaces the zero functor is not adjoint to the identity.
* The centered structures on the regular bimodule are the twists of the regular one by the
  monoidal automorphisms of the central functor, each by exactly one.
* The representations of the Klein four-group have no centered structure, as a bimodule over
  themselves, between two central structures with different half-braidings.
* The regular centered bimodules are the identities for the composition of centered bimodules,
  on both sides.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

namespace CenteredBimod

attribute [local instance] PrTensorLemmas.isMonoidal_centralAut

/-! ### The regular centered bimodule and its twists -/

/-- The regular centered bimodule of a central algebra `C` has the regular bimodule of the
underlying tensor category as its bimodule category. -/
theorem regular_toBimodCat (C : CentralAlg A B) :
    (regular C).toBimodCatB = BimodCatB.regular C.toTensCat :=
  rfl

/-- The centered structure of the regular centered bimodule of `C` at the pair `p` and the
object `m` is the half-braiding of `F (p)` with `m`. -/
theorem regular_centering (C : CentralAlg A B) (p : A.carrier × B.bop.carrier)
    (m : C.carrier) : (regular C).centering p m = (C.functor.obj p).2.β m :=
  rfl

/-- Twisting the centered structure of a centered bimodule `M` by a monoidal automorphism
`θ` of the central functor keeps the bimodule category and precedes the centered structure
by the action of `θ`. -/
theorem twist_toBimodCat_centering {C D : CentralAlg A B} (M : CenteredBimod C D)
    (θ : C.functor ≅ C.functor) [NatTrans.IsMonoidal θ.hom] (p : A.carrier × B.bop.carrier)
    (m : M.carrier) :
    (M.twist θ).toBimodCatB = M.toBimodCatB ∧
      ((M.twist θ).centering p m).hom = ((θ.hom.app p).f ⊵ₗ m) ≫ (M.centering p m).hom :=
  ⟨rfl, rfl⟩

/-- Twisting by the identity automorphism does not change the centered structure. -/
theorem twist_centering_of_hom_eq_id {C D : CentralAlg A B} (M : CenteredBimod C D)
    (θ : C.functor ≅ C.functor) [NatTrans.IsMonoidal θ.hom] (hθ : θ.hom = 𝟙 C.functor)
    (p : A.carrier × B.bop.carrier) (m : M.carrier) :
    ((M.twist θ).centering p m).hom = (M.centering p m).hom := by
  have h : (θ.hom.app p).f ⊵ₗ m = 𝟙 ((C.functor.obj p).1 ⊙ₗ m) := by
    rw [hθ]
    exact MonoidalLeftAction.id_actionHomLeft _ m
  exact (congrArg (· ≫ (M.centering p m).hom) h).trans (Category.id_comp _)

/-- The regular central algebra used in these tests is the canonical regular central algebra
of the tests for central algebras. -/
theorem regularCentralAlg_eq_canonical (A : BrTensCat k) :
    PrTensorLemmas.regularCentralAlg A = (CentralAlg.Regular.canonical A).toCentralAlg :=
  rfl

/-! ### Scalar multiples of the half-braidings -/

/-- On the regular bimodule of a central algebra `C` whose unit object is not zero, the
scalar multiple `c • β` of the half-braidings is the centered structure of a centered
bimodule exactly when `c = 1`. The third axiom of a centered structure, at the unit pair,
gives `c = c * c`, and a centered structure is invertible. The equality of the two families
of morphisms is stated across the equality of the bimodule categories. -/
theorem exists_regular_smul_iff (C : CentralAlg A B) (hC : ¬ Limits.IsZero (𝟙_ C.carrier))
    (c : k) :
    (∃ M : CenteredBimod C C, M.toBimodCatB = BimodCatB.regular C.toTensCat ∧
      HEq (fun p m => (M.centering p m).hom)
        (fun (p : A.carrier × B.bop.carrier) (m : C.carrier) =>
          c • ((C.functor.obj p).2.β m).hom)) ↔ c = 1 := by
  constructor
  · rintro ⟨⟨X, η, hn, hl, hr, ht⟩, hX, hη⟩
    dsimp only at hX hη
    subst hX
    have hη' : ∀ (p : A.carrier × B.bop.carrier) (m : C.carrier),
        (η p m).hom = c • ((C.functor.obj p).2.β m).hom := fun p m =>
      congrFun (congrFun (eq_of_heq hη) p) m
    have := C.toTensCat.isPrTensor.monoidalPreadditiveB
    have := C.toTensCat.isPrTensor.monoidalLinear
    let p : A.carrier × B.bop.carrier := 𝟙_ _
    let m : C.carrier := 𝟙_ _
    have h1 := ht p p m
    have h2 := (regular C).centering_tensor p p m
    rw [hη', hη'] at h1
    have aux : ∀ {XY X Y n : C.carrier} (d : XY ⟶ X ⊗ Y) (μ' : X ⊗ Y ⟶ XY)
        (bXY : XY ⊗ n ⟶ n ⊗ XY) (bX : X ⊗ n ⟶ n ⊗ X) (bY : Y ⊗ n ⟶ n ⊗ Y),
        bXY = (d ▷ n) ≫ (α_ X Y n).hom ≫ (X ◁ bY) ≫ (α_ X n Y).inv ≫ (bX ▷ Y) ≫
          (α_ n X Y).hom ≫ (n ◁ μ') →
        c • bXY = (d ▷ n) ≫ (α_ X Y n).hom ≫ (X ◁ (c • bY)) ≫ (α_ X n Y).inv ≫
          ((c • bX) ▷ Y) ≫ (α_ n X Y).hom ≫ (n ◁ μ') →
        c • bXY = (c * c) • bXY := by
      intro XY X Y n d μ' bXY bX bY h h'
      rw [h', h]
      simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul, smul_smul]
    have key : c • ((C.functor.obj (p ⊗ p)).2.β m).hom =
        (c * c) • ((C.functor.obj (p ⊗ p)).2.β m).hom :=
      aux (δ C.functor p p).f (μ C.functor p p).f _ _ _ h2 h1
    have e1 : C.functor.obj (p ⊗ p) ≅ 𝟙_ (Center C.carrier) :=
      C.functor.mapIso (λ_ p) ≪≫ (Functor.Monoidal.εIso C.functor).symm
    have e2 : (C.functor.obj (p ⊗ p)).1 ⊗ m ≅ 𝟙_ C.carrier :=
      whiskerRightIso ((Center.forget C.carrier).mapIso e1) m ≪≫ λ_ m
    have hZ : ¬ Limits.IsZero (m ⊗ (C.functor.obj (p ⊗ p)).1) := fun h =>
      hC (h.of_iso (((C.functor.obj (p ⊗ p)).2.β m).symm ≪≫ e2).symm)
    have hx : (c - c * c) • 𝟙 (m ⊗ (C.functor.obj (p ⊗ p)).1) = 0 := by
      have h3 : (c - c * c) • ((C.functor.obj (p ⊗ p)).2.β m).hom = 0 := by
        rw [sub_smul, key, sub_self]
      have h4 := congrArg (fun f => ((C.functor.obj (p ⊗ p)).2.β m).inv ≫ f) h3
      simpa using h4
    have h0 : c - c * c = 0 := by
      by_contra ha
      refine hZ ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
      calc 𝟙 (m ⊗ (C.functor.obj (p ⊗ p)).1)
          = (c - c * c)⁻¹ • (c - c * c) • 𝟙 (m ⊗ (C.functor.obj (p ⊗ p)).1) := by
            rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        _ = 0 := by rw [hx, smul_zero]
    have hc0 : c ≠ 0 := by
      intro h
      refine hZ ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
      have h5 := (η (p ⊗ p) m).inv_hom_id
      rw [hη', h, zero_smul, Limits.comp_zero] at h5
      exact h5.symm
    have h6 : c * (1 - c) = 0 := by rw [mul_sub, mul_one]; exact h0
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact absurd h7 hc0
    · exact (sub_eq_zero.1 h7).symm
  · rintro rfl
    refine ⟨regular C, rfl, ?_⟩
    have := C.toTensCat.isPrTensor.monoidalPreadditiveB
    have h : (fun (p : A.carrier × B.bop.carrier) (m : C.carrier) =>
        (1 : k) • ((C.functor.obj p).2.β m).hom) =
          fun p m => ((C.functor.obj p).2.β m).hom := by
      funext p m
      exact one_smul k _
    rw [h]
    rfl

variable {C D E : CentralAlg A B}

/-- On the regular bimodule of the vector spaces, as a central algebra over themselves, the
scalar multiple `c • β` of the symmetries is a centered structure exactly when `c = 1`. -/
theorem exists_regular_smul_vect_iff (k : Type u) [Field k] (c : k) :
    (∃ M : CenteredBimod (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))
        (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)),
      M.toBimodCatB = BimodCatB.regular (BrTensCat.vect k).toTensCat ∧
      HEq (fun p m => (M.centering p m).hom)
        (fun (p : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier)
            (m : (BrTensCat.vect k).carrier) =>
          c • (((PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)).functor.obj p).2.β m).hom)) ↔
      c = 1 :=
  exists_regular_smul_iff (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))
    (PrTensorLemmas.not_isZero_tensorUnit_moduleCat k) c

/-! ### Classification of the centered structures on the regular bimodule -/

/-- Every centered structure on the regular bimodule of `C` is the twist of the regular
centered bimodule by exactly one monoidal automorphism of the central functor of `C`. -/
theorem existsUnique_twist_of_toBimodCat_eq_regular (C : CentralAlg A B)
    (M : CenteredBimod C C) (hM : M.toBimodCatB = BimodCatB.regular C.toTensCat) :
    ∃! θ : C.functor ≅ C.functor, ∃ _ : NatTrans.IsMonoidal θ.hom, M = (regular C).twist θ :=
  existsUnique_eq_regular_twist C M hM

/-- The regular centered bimodule is the twist by the identity only: among the centered
structures on the regular bimodule it is the one whose monoidal automorphism is trivial. -/
theorem twist_regular_eq_regular_iff (C : CentralAlg A B) (θ : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] : (regular C).twist θ = regular C ↔ θ = Iso.refl C.functor :=
  regular_twist_eq_regular_iff C θ

/-- For the representations of a commutative group `G` and an element `g ≠ 1`, the twist of
the regular centered bimodule by the action of `g` is a second centered structure on the
regular bimodule. -/
theorem twist_regular_centralAut_ne (k : Type u) [Field k] {G : Type} [CommGroup G] {g : G}
    (hg : g ≠ 1) :
    (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G))).twist
        (PrTensorLemmas.centralAut k g) ≠
      regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)) := by
  rw [Ne, twist_regular_eq_regular_iff]
  intro h
  exact PrTensorLemmas.centralAut_hom_ne_id k hg (congrArg Iso.hom h)

/-- The representations of the Klein four-group, as a bimodule over themselves, have no centered
structure between their two central structures over the representations of the group of signs. The
half-braidings of either one are compatible with the action of that one only. -/
theorem not_exists_toBimodCatB_eq_regular_klein (k : Type u) [Field k] [NeZero (2 : k)] :
    ¬ ∃ M : CenteredBimod (PrTensorLemmas.inflKleinCentralAlg k)
        (PrTensorLemmas.inflFlipCentralAlg k),
      M.toBimodCatB =
        BimodCatB.regular (PrTensorLemmas.repBrTensCat k (ℤˣ × ℤˣ)).toTensCat :=
  PrTensorLemmas.not_exists_toBimodCatB_eq_regular k

/-! ### The third axiom and the double braiding -/

/-- The composite in which the two acting pairs cross, the one drawn in the third diagram
of the source: `η_{p, F_C (q) ⊙ₗ m}` followed by `η_{q, m ⊙ᵣ F_D (p)}`, as a morphism from
`F_C (p ⊗ q) ⊙ₗ m` to `m ⊙ᵣ F_D (p ⊗ q)` through the monoidal structures of the central
functors, the associators of the two actions and the middle associator. -/
noncomputable abbrev centeringCrossed (M : CenteredBimod C D) (p q : A.carrier × B.bop.carrier)
    (m : M.carrier) : (C.functor.obj (p ⊗ q)).1 ⊙ₗ m ⟶ m ⊙ᵣ (D.functor.obj (p ⊗ q)).1 :=
  ((δ C.functor p q).f ⊵ₗ m) ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
    (M.centering p ((C.functor.obj q).1 ⊙ₗ m)).hom ≫
      (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj q).1 m
        (D.functor.obj p).1).hom ≫
        (M.centering q (m ⊙ᵣ (D.functor.obj p).1)).hom ≫
          (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
            (m ⊴ᵣ (μ D.functor p q).f)

/-- The double braiding of two pairs `p = (a, b)` and `q = (a', b')`: the pair of the braidings
of `a` with `a'` and of `b` with `b'`, followed by the pair of the braidings of `a'` with `a`
and of `b'` with `b`. -/
abbrev doubleBraiding (p q : A.carrier × B.bop.carrier) : p ⊗ q ⟶ p ⊗ q :=
  (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p) ≫
    (Prod.mkHom (β_ q.1 p.1).hom (β_ q.2 p.2).hom : q ⊗ p ⟶ p ⊗ q)

/-- In every centered bimodule, the composite in which the two acting pairs cross,
`η_{q, m ⊙ᵣ F_D (p)} ∘ η_{p, F_C (q) ⊙ₗ m}` up to the associators, is the centered structure
`η_{p ⊗ q, m}` followed by the action of the image under `F_D` of the double braiding of `p`
and `q`. -/
theorem centering_crossed (M : CenteredBimod C D) (p q : A.carrier × B.bop.carrier)
    (m : M.carrier) :
    centeringCrossed M p q m =
      (M.centering (p ⊗ q) m).hom ≫ (m ⊴ᵣ (D.functor.map (doubleBraiding p q)).f) := by
  rw [doubleBraiding, Functor.map_comp]
  exact centering_comp_centering M p q m

/-- The composite in which the two acting pairs cross is the centered structure of their
tensor product exactly when the image of their double braiding acts on `m` by the identity:
the two forms of the third axiom agree where the double braiding is trivial, and only
there. -/
theorem centering_crossed_eq_iff (M : CenteredBimod C D) (p q : A.carrier × B.bop.carrier)
    (m : M.carrier) :
    centeringCrossed M p q m = (M.centering (p ⊗ q) m).hom ↔
      m ⊴ᵣ (D.functor.map (doubleBraiding p q)).f = 𝟙 (m ⊙ᵣ (D.functor.obj (p ⊗ q)).1) := by
  rw [doubleBraiding, Functor.map_comp]
  exact centering_comp_centering_eq_iff M p q m

/-- In the regular centered bimodule of the Klein four-group representations with their
braiding that is not symmetric, the composite in which the two acting pairs cross is not the
centered structure of their tensor product: the crossing form of the third axiom fails for the
identity bimodule of a braided tensor category that is not symmetric. -/
theorem exists_centering_crossed_ne_klein (k : Type u) [Field k] [NeZero (2 : k)] :
    ∃ (p q : (BrTensCat.klein k).carrier × (BrTensCat.klein k).bop.carrier)
      (m : (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.klein k))).carrier),
      centeringCrossed (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.klein k))) p q m ≠
        ((regular (PrTensorLemmas.regularCentralAlg (BrTensCat.klein k))).centering
          (p ⊗ q) m).hom := by
  refine ⟨(PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₁ k), 𝟙_ _),
    (PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₂ k), 𝟙_ _),
    (𝟙_ (BrTensCat.klein k).carrier : (BrTensCat.klein k).carrier), ?_⟩
  intro h
  have h1 := (centering_comp_centering_eq_iff
    (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.klein k))) _ _ _).1 h
  exact PrTensorLemmas.whiskerLeft_regularFunctor_map_braiding_comp_ne_id
    (BrTensCat.klein k).carrier (PrTensorLemmas.kleinBraiding_not_symmetric k) h1

/-- The conditions of the source's definition with its third diagram as it is drawn, for a family
of isomorphisms `η_{p,m} : F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)` on a bimodule category `X`: naturality, the
compatibilities with the left and with the right action, and a diagram in which the two acting
pairs cross, `η_{p ⊗ q, m} = η_{q, m ⊙ᵣ F_D (p)} ∘ η_{p, F_C (q) ⊙ₗ m}`. -/
structure IsCenteredAsDrawn (X : BimodCatB C.toTensCat D.toTensCat)
    (η : ∀ (p : A.carrier × B.bop.carrier) (m : X.carrier),
      (C.functor.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (D.functor.obj p).1) : Prop where
  naturality {p p' : A.carrier × B.bop.carrier} {m m' : X.carrier} (f : p ⟶ p') (g : m ⟶ m') :
    ((C.functor.map f).f ⊙ₗₘ g) ≫ (η p' m').hom = (η p m).hom ≫ (g ⊙ᵣₘ (D.functor.map f).f)
  left (p : A.carrier × B.bop.carrier) (c : C.carrier) (m : X.carrier) :
    (η p (c ⊙ₗ m)).hom =
      (αₗ (C.functor.obj p).1 c m).inv ≫ (((C.functor.obj p).2.β c).hom ⊵ₗ m) ≫
        (αₗ c (C.functor.obj p).1 m).hom ≫ (c ⊴ₗ (η p m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso c m (D.functor.obj p).1).inv
  right (p : A.carrier × B.bop.carrier) (m : X.carrier) (d : D.carrier) :
    (η p (m ⊙ᵣ d)).hom =
      (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m d).inv ≫
        ((η p m).hom ⊵ᵣ d) ≫ (αᵣ m (D.functor.obj p).1 d).inv ≫
          (m ⊴ᵣ ((D.functor.obj p).2.β d).hom) ≫ (αᵣ m d (D.functor.obj p).1).hom
  tensor (p q : A.carrier × B.bop.carrier) (m : X.carrier) :
    (η (p ⊗ q) m).hom =
      ((δ C.functor p q).f ⊵ₗ m) ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
        (η p ((C.functor.obj q).1 ⊙ₗ m)).hom ≫
          (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj q).1 m
            (D.functor.obj p).1).hom ≫
            (η q (m ⊙ᵣ (D.functor.obj p).1)).hom ≫
              (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫ (m ⊴ᵣ (μ D.functor p q).f)

/-- A composite with a morphism and its inverse. -/
theorem comp_eq_comp_comp_inverse {X : Type*} [Category X] {a b c d : X} (f : a ⟶ b)
    (u : b ⟶ c) (g : c ⟶ d) (g' : d ⟶ c) (h : g ≫ g' = 𝟙 c) :
    f ≫ u = (f ≫ u ≫ g) ≫ g' := by
  simp only [Category.assoc, h, Category.comp_id]

/-- Cancelling two isomorphisms. -/
theorem eq_of_conjugate_eq {X : Type*} [Category X] {a a' b b' : X} (f : a ⟶ a')
    (f' : a' ⟶ a) (g : b ⟶ b') (g' : b' ⟶ b) (e : a ⟶ b) (e' : a' ⟶ b') (u : a ⟶ b)
    (hf : f ≫ f' = 𝟙 a) (hg : g ≫ g' = 𝟙 b) (hn : f ≫ e' = e ≫ g)
    (he : e' = f' ≫ u ≫ g) : e = u := by
  rw [← Category.comp_id e, ← hg, ← Category.assoc, ← hn, he]
  simp only [Category.assoc, hg, Category.comp_id]
  rw [← Category.assoc, hf, Category.id_comp]

/-- When the braidings of `A` and `B` are symmetries, the centered structures on a bimodule
category are the families that satisfy the source's conditions with its third diagram as it is
drawn. -/
theorem exists_centeredBimod_iff_isCenteredAsDrawn
    (hA : ∀ a a' : A.carrier, (β_ a a').hom ≫ (β_ a' a).hom = 𝟙 (a ⊗ a'))
    (hB : ∀ b b' : B.bop.carrier, (β_ b b').hom ≫ (β_ b' b).hom = 𝟙 (b ⊗ b'))
    (X : BimodCatB C.toTensCat D.toTensCat)
    (η : ∀ (p : A.carrier × B.bop.carrier) (m : X.carrier),
      (C.functor.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (D.functor.obj p).1) :
    (∃ M : CenteredBimod C D, M.toBimodCatB = X ∧ HEq M.centering η) ↔ IsCenteredAsDrawn X η := by
  have hβ : ∀ p q : A.carrier × B.bop.carrier,
      (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p) ≫
        (Prod.mkHom (β_ q.1 p.1).hom (β_ q.2 p.2).hom : q ⊗ p ⟶ p ⊗ q) = 𝟙 (p ⊗ q) :=
    fun p q => Prod.hom_ext (hA p.1 q.1) (hB p.2 q.2)
  have hC : ∀ p q : A.carrier × B.bop.carrier,
      (C.functor.map (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p)).f ≫
        (C.functor.map (Prod.mkHom (β_ q.1 p.1).hom (β_ q.2 p.2).hom : q ⊗ p ⟶ p ⊗ q)).f =
        𝟙 (C.functor.obj (p ⊗ q)).1 := fun p q =>
    congrArg Center.Hom.f ((C.functor.map_comp _ _).symm.trans
      ((congrArg C.functor.map (hβ p q)).trans (C.functor.map_id _)))
  have hD : ∀ p q : A.carrier × B.bop.carrier,
      (D.functor.map (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p)).f ≫
        (D.functor.map (Prod.mkHom (β_ q.1 p.1).hom (β_ q.2 p.2).hom : q ⊗ p ⟶ p ⊗ q)).f =
        𝟙 (D.functor.obj (p ⊗ q)).1 := fun p q =>
    congrArg Center.Hom.f ((D.functor.map_comp _ _).symm.trans
      ((congrArg D.functor.map (hβ p q)).trans (D.functor.map_id _)))
  constructor
  · rintro ⟨M, rfl, h⟩
    obtain rfl := eq_of_heq h
    exact ⟨M.centering_naturality, M.centering_left, M.centering_right, fun p q m =>
      ((centering_comp_centering_eq_iff M p q m).2 ((congrArg (m ⊴ᵣ ·) (hD p q)).trans
        (MonoidalRightAction.actionHomRight_id _ _))).symm⟩
  · intro h
    refine ⟨⟨X, η, h.naturality, h.left, h.right, fun q p m => ?_⟩, rfl, HEq.rfl⟩
    have hC' : (μ C.functor q p).f ≫ (δ C.functor q p).f = 𝟙 _ := by
      rw [← Center.comp_f, Functor.Monoidal.μ_δ]
      rfl
    have hD' : (μ D.functor q p).f ≫ (δ D.functor q p).f = 𝟙 _ := by
      rw [← Center.comp_f, Functor.Monoidal.μ_δ]
      rfl
    have hn := h.naturality
      (Prod.mkHom (β_ q.1 p.1).hom (β_ q.2 p.2).hom : q ⊗ p ⟶ p ⊗ q) (𝟙 m)
    rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at hn
    have hD₂ : (m ⊴ᵣ (D.functor.map (Prod.mkHom (β_ q.1 p.1).hom (β_ q.2 p.2).hom :
        q ⊗ p ⟶ p ⊗ q)).f) ≫ (m ⊴ᵣ (D.functor.map (Prod.mkHom (β_ p.1 q.1).hom
          (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p)).f) = 𝟙 _ := by
      rw [← MonoidalRightAction.actionHomRight_comp, hD q p]
      exact MonoidalRightAction.actionHomRight_id _ _
    have hC₂ : ((C.functor.map (Prod.mkHom (β_ q.1 p.1).hom (β_ q.2 p.2).hom :
        q ⊗ p ⟶ p ⊗ q)).f ⊵ₗ m) ≫ ((C.functor.map (Prod.mkHom (β_ p.1 q.1).hom
          (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p)).f ⊵ₗ m) = 𝟙 _ := by
      rw [← MonoidalLeftAction.comp_actionHomLeft, hC q p]
      exact MonoidalLeftAction.id_actionHomLeft _ _
    generalize hU : ((δ C.functor q p).f ⊵ₗ m) ≫ _ = U
    have key : (η (p ⊗ q) m).hom = ((C.functor.map (Prod.mkHom (β_ p.1 q.1).hom
        (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p)).f ⊵ₗ m) ≫ U ≫ (m ⊴ᵣ (D.functor.map (Prod.mkHom
          (β_ q.1 p.1).hom (β_ q.2 p.2).hom : q ⊗ p ⟶ p ⊗ q)).f) := by
      refine (h.tensor p q m).trans ((PrTensorLemmas.crossed_composite_eq
        (δ C.functor p q).f (μ D.functor p q).f
        (δ C.functor q p).f (μ C.functor q p).f hC' (μ D.functor q p).f (δ D.functor q p).f hD'
        ((C.functor.obj p).2.β (C.functor.obj q).1).hom
        ((D.functor.obj q).2.β (D.functor.obj p).1).hom (η p m).hom
        (η q m).hom _ (h.left p _ m) _ (h.right q m _) U hU.symm _
        (C.delta_halfBraiding_mu p q) _ (D.delta_halfBraiding_mu q p)
        (((C.functor.map (Prod.mkHom (β_ p.1 q.1).hom
          (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p)).f ⊵ₗ m) ≫ U ≫ (m ⊴ᵣ (D.functor.map (Prod.mkHom
          (β_ q.1 p.1).hom (β_ q.2 p.2).hom : q ⊗ p ⟶ p ⊗ q)).f)) (D.functor.map (Prod.mkHom
          (β_ p.1 q.1).hom (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p)).f ?_).trans ?_)
      · exact comp_eq_comp_comp_inverse _ _ _ _ hD₂
      · rw [hD p q]
        exact (congrArg (_ ≫ ·) (MonoidalRightAction.actionHomRight_id _ _)).trans
          (Category.comp_id _)
    exact eq_of_conjugate_eq _ _ _ _ _ _ _ hC₂ hD₂ hn key

/-- For the Klein four-group representations with their braiding that is not symmetric, the
half-braidings on the regular bimodule, the source's identity 2-morphism, do not satisfy the
source's conditions with its third diagram as it is drawn. -/
theorem not_isCenteredAsDrawn_regular_klein (k : Type u) [Field k] [NeZero (2 : k)] :
    ¬ IsCenteredAsDrawn
      (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.klein k))).toBimodCatB
      (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.klein k))).centering := fun h =>
  let ⟨p, q, m, hne⟩ := exists_centering_crossed_ne_klein k
  hne (h.tensor p q m).symm

/-- At the unit pair the centered structure is the composite of the unit constraints of the
two central functors and the unitors of the two actions. -/
theorem centering_tensorUnit (M : CenteredBimod C D) (m : M.carrier) :
    (M.centering (𝟙_ (A.carrier × B.bop.carrier)) m).hom =
      ((η C.functor).f ⊵ₗ m) ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ (m ⊴ᵣ (ε D.functor).f) :=
  centering_unit M m

/-! ### The regular centered bimodule as identity for composition -/

/-- The centered structure of the regular centered bimodule of `C`, as a morphism of `C` from
`F_C (p) ⊗ c` to `c ⊗ F_C (p)`. -/
abbrev regularCentering (C : CentralAlg A B) (p : A.carrier × B.bop.carrier) (c : C.carrier) :
    (C.functor.obj p).1 ⊗ c ⟶ c ⊗ (C.functor.obj p).1 :=
  ((regular C).centering p c).hom

/-- The left unit law on centered structures: on an object `c ⊙ₗ m` of a centered bimodule `M`,
the centered structure of `M` is that of the regular centered bimodule of `C` on `c` followed by
that of `M` on `m`. -/
theorem centering_actionLeft (M : CenteredBimod C D) (p : A.carrier × B.bop.carrier)
    (c : C.carrier) (m : M.carrier) :
    (M.centering p (c ⊙ₗ m)).hom =
      (αₗ (C.functor.obj p).1 c m).inv ≫ (regularCentering C p c ⊵ₗ m) ≫
        (αₗ c (C.functor.obj p).1 m).hom ≫ (c ⊴ₗ (M.centering p m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso c m (D.functor.obj p).1).inv :=
  M.centering_left p c m

/-- The right unit law on centered structures: on an object `m ⊙ᵣ d` of a centered bimodule `M`,
the centered structure of `M` is that of `M` on `m` followed by that of the regular centered
bimodule of `D` on `d`. -/
theorem centering_actionRight (M : CenteredBimod C D) (p : A.carrier × B.bop.carrier)
    (m : M.carrier) (d : D.carrier) :
    (M.centering p (m ⊙ᵣ d)).hom =
      (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m d).inv ≫
        ((M.centering p m).hom ⊵ᵣ d) ≫ (αᵣ m (D.functor.obj p).1 d).inv ≫
          (m ⊴ᵣ regularCentering D p d) ≫ (αᵣ m d (D.functor.obj p).1).hom :=
  M.centering_right p m d

/-- The unit laws of composition: every centered bimodule `M` between `C` and `D` is the composite
of the regular centered bimodule of `C` with `M`, through the left action of `C`, and of `M` with
the regular centered bimodule of `D`, through the right action of `D`. -/
theorem exists_composite_regular (M : CenteredBimod C D) :
    (∃ c : Composite (regular C) M M,
        c.toComposite = BimodCatB.Composite.ofLeftAction M.toBimodCatB) ∧
      ∃ c : Composite M (regular D) M,
        c.toComposite = BimodCatB.Composite.ofRightAction M.toBimodCatB :=
  ⟨⟨Composite.ofLeftAction M, rfl⟩, ⟨Composite.ofRightAction M, rfl⟩⟩

/-! ### Morphisms of centered bimodules -/

/-- A morphism of centered bimodules is determined by its cocontinuous bimodule functor:
being centered is a property. -/
theorem hom_ext {M N : CenteredBimod C D} {F G : M ⟶ N} (h : F.toHom = G.toHom) : F = G := by
  obtain ⟨F₁, hF⟩ := F
  obtain ⟨G₁, hG⟩ := G
  dsimp only at h
  subst h
  rfl

/-- The identity morphism of a centered bimodule is the identity bimodule functor, and the
composite of two morphisms is the composite of the bimodule functors, in diagrammatic
order. -/
theorem id_comp_toHom {M N P : CenteredBimod C D} (F : M ⟶ N) (G : N ⟶ P) :
    (𝟙 M : M ⟶ M).toHom = 𝟙 M.toBimodCatB ∧ (F ≫ G).toHom = F.toHom ≫ G.toHom :=
  ⟨rfl, rfl⟩

/-- The identity bimodule functor is a morphism of centered bimodules from `M` to its twist
by `θ` exactly when every `θ_p` acts on every object of `M` by the identity. -/
theorem exists_hom_twist_iff (M : CenteredBimod C D) (θ : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] :
    (∃ F : M ⟶ M.twist θ, F.toHom = 𝟙 M.toBimodCatB) ↔
      ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier),
        (θ.hom.app p).f ⊵ₗ m = 𝟙 ((C.functor.obj p).1 ⊙ₗ m) :=
  exists_hom_toHom_eq_id_twist_iff M θ

/-- The identity bimodule functor of the regular bimodule of `C` is a morphism of centered
bimodules from the regular centered bimodule to its twist by `θ` exactly when `θ` is the
identity: a bimodule functor between centered bimodules need not be centered, and the
regular bimodule carries a different centered structure for every other `θ`. -/
theorem exists_hom_regular_twist_iff (C : CentralAlg A B) (θ : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] :
    (∃ F : regular C ⟶ (regular C).twist θ, F.toHom = 𝟙 (regular C).toBimodCatB) ↔
      ∀ p : A.carrier × B.bop.carrier, θ.hom.app p = 𝟙 (C.functor.obj p) :=
  exists_hom_toHom_eq_id_regular_twist_iff C θ

/-- For the representations of a commutative group `G` and an element `g ≠ 1`, the identity
functor of the regular bimodule is not a morphism of centered bimodules from the regular
centered bimodule to its twist by the action of `g`. -/
theorem not_exists_hom_regular_twist_centralAut (k : Type u) [Field k] {G : Type} [CommGroup G]
    {g : G} (hg : g ≠ 1) :
    ¬ ∃ F : regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)) ⟶
        (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G))).twist
          (PrTensorLemmas.centralAut k g),
      F.toHom = 𝟙 _ := by
  rw [exists_hom_regular_twist_iff]
  intro h
  exact PrTensorLemmas.centralAut_hom_ne_id k hg (NatTrans.ext (funext h))

/-- Tensoring on the right with an object `w` of a braided tensor category `A` is a morphism
of centered bimodules from the regular centered bimodule of `A` to itself exactly when `w`
is transparent: its double braiding with every object is the identity. -/
theorem exists_hom_tensorRightHom_iff (A : BrTensCat k) (w : A.carrier) :
    (∃ F : regular (PrTensorLemmas.regularCentralAlg A) ⟶
        regular (PrTensorLemmas.regularCentralAlg A),
      F.toHom = BimodCatB.tensorRightHom A w) ↔
      ∀ b : A.carrier, (β_ b w).hom ≫ (β_ w b).hom = 𝟙 (b ⊗ w) :=
  exists_hom_toHom_eq_tensorRightHom_iff A w

/-- Tensoring on the left with an object `w` of a braided tensor category `A`, with the braidings as
left lineators, is a morphism of centered bimodules from the regular centered bimodule of `A` to
itself exactly when `w` is in the Müger centre of `A`. -/
theorem exists_hom_tensorLeftHom_iff (A : BrTensCat k) (w : A.carrier) :
    (∃ F : regular (PrTensorLemmas.regularCentralAlg A) ⟶
        regular (PrTensorLemmas.regularCentralAlg A),
      F.toHom = BimodCatB.tensorLeftHom A w) ↔
      ∀ a : A.carrier, (β_ w a).hom ≫ (β_ a w).hom = 𝟙 (w ⊗ a) :=
  exists_hom_toHom_eq_tensorLeftHom_iff A w

/-- Tensoring with a vector space `W` is a morphism of centered bimodules from the regular
centered bimodule of the vector spaces to itself: a morphism that is not an identity. -/
theorem exists_hom_tensorRightHom_vect (k : Type u) [Field k] (W : ModuleCat.{u} k) :
    ∃ F : regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)) ⟶
        regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)),
      F.toHom = BimodCatB.tensorRightHom (BrTensCat.vect k) W :=
  (exists_hom_tensorRightHom_iff (BrTensCat.vect k) W).2 fun b =>
    SymmetricCategory.symmetry (C := ModuleCat.{u} k) b W

/-- In the Klein four-group representations with their braiding that is not symmetric,
tensoring with the second sign character is a bimodule functor of the regular bimodule that is
not a morphism of centered bimodules: the character is not transparent. -/
theorem not_exists_hom_tensorRightHom_klein (k : Type u) [Field k] [NeZero (2 : k)] :
    ¬ ∃ F : regular (PrTensorLemmas.regularCentralAlg (BrTensCat.klein k)) ⟶
        regular (PrTensorLemmas.regularCentralAlg (BrTensCat.klein k)),
      F.toHom = BimodCatB.tensorRightHom (BrTensCat.klein k)
        (PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₂ k)) := fun h =>
  PrTensorLemmas.kleinBraiding_not_symmetric k
    ((exists_hom_tensorRightHom_iff (BrTensCat.klein k) _).1 h
      (PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₁ k)))

/-! ### The bicategory of centered bimodules -/

/-- The 2-morphisms between two centered bimodule functors are the 2-morphisms between the
underlying bimodule functors: being centered puts no condition on a bimodule
transformation. -/
theorem hom₂_eq {M N : CenteredBimod C D} (F G : M ⟶ N) : (F ⟶ G) = (F.toHom ⟶ G.toHom) :=
  rfl

/-- The 2-morphisms between two centered bimodule functors are the natural transformations
of the underlying functors that commute with the lineators of both actions: a 2-morphism is
determined by its natural transformation, and the natural transformations that occur are the
bimodule transformations. -/
theorem hom₂_injective_range {M N : CenteredBimod C D} (F G : M ⟶ N) :
    Function.Injective (fun η : F ⟶ G => η.1) ∧
      Set.range (fun η : F ⟶ G => η.1) =
        {η | TensorCat.IsBimoduleTransformation C.carrier D.carrier η} :=
  ⟨fun _ _ h => Subtype.ext h,
    Set.ext fun η => ⟨fun ⟨θ, hθ⟩ => hθ ▸ θ.2, fun h => ⟨⟨η, h⟩, rfl⟩⟩⟩

/-- Identities and composites of 2-morphisms are those of natural transformations. -/
theorem hom₂_id_comp_app {M N : CenteredBimod C D} {F G H : M ⟶ N} (η : F ⟶ G) (θ : G ⟶ H)
    (m : M.carrier) :
    (𝟙 F : F ⟶ F).1.app m = 𝟙 (F.toHom.toBimoduleFunctor.toFunctor.obj m) ∧
      (η ≫ θ).1.app m = η.1.app m ≫ θ.1.app m :=
  ⟨rfl, rfl⟩

/-- Whiskering a 2-morphism `η` on the left by a centered bimodule functor `F` evaluates `η`
on the values of `F`; whiskering a 2-morphism `θ` on the right by `G` applies `G` to the
components of `θ`. -/
theorem whisker_app {M N P : CenteredBimod C D} {F F' : M ⟶ N} {G G' : N ⟶ P} (θ : F ⟶ F')
    (η : G ⟶ G') (m : M.carrier) :
    (Bicategory.whiskerLeft F η).1.app m =
        η.1.app (F.toHom.toBimoduleFunctor.toFunctor.obj m) ∧
      (Bicategory.whiskerRight θ G).1.app m =
        G.toHom.toBimoduleFunctor.toFunctor.map (θ.1.app m) :=
  ⟨rfl, rfl⟩

/-- The associator and the unitors of the bicategory of centered bimodules have identity
components. -/
theorem associator_unitors_app {M N P Q : CenteredBimod C D} (F : M ⟶ N) (G : N ⟶ P)
    (H : P ⟶ Q) (m : M.carrier) :
    (Bicategory.associator F G H).hom.1.app m =
        𝟙 (H.toHom.toBimoduleFunctor.toFunctor.obj (G.toHom.toBimoduleFunctor.toFunctor.obj
          (F.toHom.toBimoduleFunctor.toFunctor.obj m))) ∧
      (Bicategory.leftUnitor F).hom.1.app m = 𝟙 (F.toHom.toBimoduleFunctor.toFunctor.obj m) ∧
      (Bicategory.rightUnitor F).hom.1.app m = 𝟙 (F.toHom.toBimoduleFunctor.toFunctor.obj m) :=
  ⟨rfl, rfl, rfl⟩

/-- Multiplication by a scalar is a 2-endomorphism of every centered bimodule functor: the
2-morphisms are linear over the ground field. -/
theorem exists_hom₂_smul {M N : CenteredBimod C D} (F : M ⟶ N) (c : k) :
    ∃ η : F ⟶ F, ∀ m, η.1.app m = c • 𝟙 (F.toHom.toBimoduleFunctor.toFunctor.obj m) := by
  refine ⟨⟨{ app := fun m => c • 𝟙 _, naturality := fun _ _ _ => by simp }, ?_, ?_⟩,
    fun m => rfl⟩
  · intro x m
    have := (N.toBimodCatB.leftAction_bilinear.1 x).2.1
    have h : x ⊴ₗ (c • 𝟙 (F.toHom.toBimoduleFunctor.toFunctor.obj m)) =
        c • 𝟙 (x ⊙ₗ F.toHom.toBimoduleFunctor.toFunctor.obj m) := by
      have h' := ((MonoidalLeftAction.curriedAction C.toTensCat.carrier
        N.toBimodCatB.carrier).obj x).map_smul c (𝟙 (F.toHom.toBimoduleFunctor.toFunctor.obj m))
      simp at h'
      exact h'
    simp [h]
  · intro m d
    have := (N.toBimodCatB.rightAction_bilinear.1 d).2.1
    have h : (c • 𝟙 (F.toHom.toBimoduleFunctor.toFunctor.obj m)) ⊵ᵣ d =
        c • 𝟙 (F.toHom.toBimoduleFunctor.toFunctor.obj m ⊙ᵣ d) := by
      have h' := ((MonoidalRightAction.curriedAction D.toTensCat.carrier
        N.toBimodCatB.carrier).obj d).map_smul c (𝟙 (F.toHom.toBimoduleFunctor.toFunctor.obj m))
      simp at h'
      exact h'
    simp [h]

/-- Not every 2-morphism is invertible: over the vector spaces, the identity functor of the
regular centered bimodule has an idempotent 2-endomorphism other than the identity, the zero
transformation. -/
theorem exists_hom₂_comp_self_eq_ne_id (k : Type u) [Field k] :
    ∃ η : 𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))) ⟶
        𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))),
      η ≫ η = η ∧ η ≠ 𝟙 (𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))) := by
  obtain ⟨η, hη⟩ := exists_hom₂_smul
    (𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))) (0 : k)
  refine ⟨η, ?_, ?_⟩
  · apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    change η.1.app m ≫ η.1.app m = η.1.app m
    rw [hη m, zero_smul, Limits.zero_comp]
  · intro h
    have h1 := congrArg (fun t => t.1.app (𝟙_ (ModuleCat.{u} k))) h
    have h2 : (0 : k) • 𝟙 (𝟙_ (ModuleCat.{u} k)) = 𝟙 (𝟙_ (ModuleCat.{u} k)) :=
      (hη (𝟙_ (ModuleCat.{u} k))).symm.trans h1
    rw [zero_smul] at h2
    exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
      ((Limits.IsZero.iff_id_eq_zero _).2 h2.symm)

/-- A 2-endomorphism of the identity 1-morphism of the regular centered bimodule is
determined by its component at the unit object: its component at `x` is `x ⊗ -` applied to
that component, up to the right unitor. -/
theorem hom₂_id_regular_app (C : CentralAlg A B)
    (η : (𝟙 (regular C) : regular C ⟶ regular C) ⟶ 𝟙 (regular C)) (x : C.carrier) :
    η.1.app x = (ρ_ x).inv ≫ x ◁ η.1.app (𝟙_ C.carrier) ≫ (ρ_ x).hom := by
  have key : ∀ θ : (𝟙 (BimodCatB.regular C.toTensCat) :
      BimodCatB.regular C.toTensCat ⟶ BimodCatB.regular C.toTensCat) ⟶
        𝟙 (BimodCatB.regular C.toTensCat),
      θ.1.app x = (ρ_ x).inv ≫ x ◁ θ.1.app (𝟙_ C.carrier) ≫ (ρ_ x).hom := by
    intro θ
    have h₁ : x ◁ θ.1.app (𝟙_ C.carrier) = θ.1.app (x ⊗ 𝟙_ C.carrier) := by
      have h := θ.2.1 x (𝟙_ C.carrier)
      change 𝟙 _ ≫ x ◁ θ.1.app (𝟙_ C.carrier) = θ.1.app (x ⊗ 𝟙_ C.carrier) ≫ 𝟙 _ at h
      rwa [Category.id_comp, Category.comp_id] at h
    have h₂ : (ρ_ x).hom ≫ θ.1.app x = θ.1.app (x ⊗ 𝟙_ C.carrier) ≫ (ρ_ x).hom :=
      θ.1.naturality (ρ_ x).hom
    exact ((Iso.eq_inv_comp (ρ_ x)).2 h₂).trans
      (congrArg (fun f => (ρ_ x).inv ≫ f ≫ (ρ_ x).hom) h₁.symm)
  exact key η

/-- Not every natural transformation between the functors underlying two 1-morphisms is a
2-morphism of the bicategory of centered bimodules. For the representations of a commutative
group `G` and an element `g ≠ 1`, the action of `g` is a natural automorphism of the identity
functor; it is the identity on the trivial representation and not on the representation on
the functions on `G`, so it underlies no 2-endomorphism of the identity 1-morphism of the
regular centered bimodule. -/
theorem hom₂_id_regular_ne_actionCentralAut (k : Type u) [Field k] {G : Type} [CommGroup G]
    {g : G} (hg : g ≠ 1)
    (η : 𝟙 (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G))) ⟶
      𝟙 (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)))) :
    η.1 ≠ (PrTensorLemmas.actionCentralAut (ModuleCat.{u} k) g).hom := by
  intro hη
  have h := hom₂_id_regular_app
    (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)) η
    (PrTensorLemmas.functionRep k G)
  rw [hη] at h
  have h1 : (PrTensorLemmas.actionCentralAut (ModuleCat.{u} k) g).hom.app
      (𝟙_ (Action (ModuleCat.{u} k) G)) = 𝟙 (𝟙_ (Action (ModuleCat.{u} k) G)) := by
    ext : 1
    rfl
  refine PrTensorLemmas.actionCentralAut_hom_app_functionRep_ne_id k G hg (h.trans ?_)
  change (ρ_ _).inv ≫ _ ◁ (PrTensorLemmas.actionCentralAut (ModuleCat.{u} k) g).hom.app
    (𝟙_ (Action (ModuleCat.{u} k) G)) ≫ (ρ_ _).hom = _
  rw [h1, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  rfl

/-! ### Adjunctions in the bicategory of centered bimodules -/

/-- An adjunction in the bicategory of centered bimodules is an adjunction between the
underlying functors whose unit and counit are bimodule transformations. -/
theorem nonempty_adjunction_iff {M N : CenteredBimod C D} {F : M ⟶ N} {G : N ⟶ M} :
    Nonempty (Bicategory.Adjunction F G) ↔
      ∃ (adj : F.toHom.toBimoduleFunctor.toFunctor ⊣ G.toHom.toBimoduleFunctor.toFunctor)
        (η : 𝟙 M ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 N), η.1 = adj.unit ∧ ε.1 = adj.counit :=
  ⟨fun ⟨adj⟩ => ⟨adjunctionToFunctor adj, adj.unit, adj.counit, rfl, rfl⟩,
    fun ⟨adj, η, ε, hη, hε⟩ => ⟨adjunctionOfFunctor adj η ε hη hε⟩⟩

/-- The identity functor of a centered bimodule is adjoint to itself in the bicategory, with
a unit whose components are identities. -/
theorem exists_adjunction_id (M : CenteredBimod C D) :
    ∃ adj : Bicategory.Adjunction (𝟙 M) (𝟙 M), ∀ m : M.carrier, adj.unit.1.app m = 𝟙 m :=
  ⟨Bicategory.Adjunction.id M, fun _ => rfl⟩

/-- Adjunctions in the bicategory compose: if `F₁ ⊣ G₁` and `F₂ ⊣ G₂` then
`F₁ ≫ F₂ ⊣ G₂ ≫ G₁`. -/
theorem nonempty_adjunction_comp {M N P : CenteredBimod C D} {F₁ : M ⟶ N} {G₁ : N ⟶ M}
    {F₂ : N ⟶ P} {G₂ : P ⟶ N} (adj₁ : Bicategory.Adjunction F₁ G₁)
    (adj₂ : Bicategory.Adjunction F₂ G₂) :
    Nonempty (Bicategory.Adjunction (F₁ ≫ F₂) (G₂ ≫ G₁)) :=
  ⟨adj₁.comp adj₂⟩

/-- Two right adjoints of a centered bimodule functor in the bicategory have isomorphic
underlying functors. -/
theorem nonempty_iso_toFunctor_of_adjunction {M N : CenteredBimod C D} {F : M ⟶ N}
    {G G' : N ⟶ M} (adj : Bicategory.Adjunction F G) (adj' : Bicategory.Adjunction F G') :
    Nonempty (G.toHom.toBimoduleFunctor.toFunctor ≅ G'.toHom.toBimoduleFunctor.toFunctor) :=
  ⟨(adjunctionToFunctor adj).rightAdjointUniq (adjunctionToFunctor adj')⟩

/-- A centered bimodule functor that has a right adjoint in the bicategory preserves compact
objects: its right adjoint is cocontinuous, so preserves filtered colimits. -/
theorem preservesCompactObjects_of_adjunction {M N : CenteredBimod C D} {F : M ⟶ N}
    {G : N ⟶ M} (adj : Bicategory.Adjunction F G) :
    PreservesCompactObjects F.toHom.toBimoduleFunctor.toFunctor := by
  intro X hX
  have := G.toHom.preservesColimits
  have := Cardinal.fact_isRegular_aleph0.{u}
  exact (adjunctionToFunctor adj).isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0 X

/-- An adjunction that does not consist of identities: the zero functors between two
centered bimodules, in the two directions, are adjoint in the bicategory. -/
theorem nonempty_adjunction_zeroCenteredHom (M N : CenteredBimod C D) :
    Nonempty (Bicategory.Adjunction (PrTensorLemmas.zeroCenteredHom M N)
      (PrTensorLemmas.zeroCenteredHom N M)) :=
  ⟨zeroAdjunction M N⟩

/-- If the zero endofunctor of a centered bimodule is left or right adjoint to the identity
in the bicategory, then every object of the bimodule is a zero object. -/
theorem isZero_of_adjunction_zeroCenteredHom_id (M : CenteredBimod C D)
    (h : Nonempty (Bicategory.Adjunction (PrTensorLemmas.zeroCenteredHom M M) (𝟙 M)) ∨
      Nonempty (Bicategory.Adjunction (𝟙 M) (PrTensorLemmas.zeroCenteredHom M M)))
    (m : M.carrier) : Limits.IsZero m := by
  have key : ∀ (a : m ⟶ PrTensorLemmas.bimodZeroObject M.toBimodCatB)
      (b : PrTensorLemmas.bimodZeroObject M.toBimodCatB ⟶ m), a ≫ b = 𝟙 m → Limits.IsZero m := by
    intro a b hab
    rw [Limits.IsZero.iff_id_eq_zero, ← hab,
      (PrTensorLemmas.isZero_bimodZeroObject M.toBimodCatB).eq_of_tgt a 0, Limits.zero_comp]
  rcases h with ⟨⟨adj⟩⟩ | ⟨⟨adj⟩⟩
  · exact key _ _ ((adjunctionToFunctor adj).right_triangle_components m)
  · exact key _ _ ((adjunctionToFunctor adj).left_triangle_components m)

/-- On the regular centered bimodule of the vector spaces the zero functor is neither left
nor right adjoint to the identity. -/
theorem not_nonempty_adjunction_zeroCenteredHom_id_vect (k : Type u) [Field k] :
    ¬ Nonempty (Bicategory.Adjunction
        (PrTensorLemmas.zeroCenteredHom
          (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))
          (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))))
        (𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))))) ∧
      ¬ Nonempty (Bicategory.Adjunction
        (𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))))
        (PrTensorLemmas.zeroCenteredHom
          (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))
          (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))))) :=
  ⟨fun h => PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
      (isZero_of_adjunction_zeroCenteredHom_id _ (Or.inl h) (𝟙_ (ModuleCat.{u} k))),
    fun h => PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
      (isZero_of_adjunction_zeroCenteredHom_id _ (Or.inr h) (𝟙_ (ModuleCat.{u} k)))⟩

/-- The 2-endomorphisms of the identity 1-morphism of the regular centered bimodule of the
vector spaces are the scalars. -/
theorem exists_smul_of_hom₂_id_vect (k : Type u) [Field k]
    (η : 𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))) ⟶
      𝟙 (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))) :
    ∃ c : k, ∀ m : ModuleCat.{u} k, η.1.app m = c • 𝟙 m := by
  let τ : 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k) := η.1
  refine ⟨(τ.app (ModuleCat.of k k)).hom (1 : k), fun m => ?_⟩
  change τ.app m = _
  ext v
  have h := τ.naturality (ModuleCat.ofHom (LinearMap.toSpanSingleton k m v))
  have h' := congrArg (fun f => f.hom (1 : k)) h
  simp at h'
  simp
  exact h'

end CenteredBimod

end PrTensor
