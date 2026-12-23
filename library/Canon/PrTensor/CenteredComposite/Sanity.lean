/-
Tests for the composition of centered bimodule categories.
-/
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.CenteredCompositeExistence
import Canon.PrTensor.Centered.Sanity
import Canon.PrTensor.CenteredComposite

/-!
# Tests for composites of centered bimodules

* The regular centered bimodules are units for the composition of centered bimodules; every
  composite of the underlying bimodules carries exactly one centered structure making it a
  composite of centered bimodules, and that structure cannot be twisted.
* The composite of a twisted regular bimodule with `M` is the twist of `M`, not `M`.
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

variable {C D E : CentralAlg A B}

/-! ### Composites of centered bimodules -/

/-- The left unit law of the composition of centered bimodules: the left action presents a
centered bimodule `M` as the composite of the regular centered bimodule of `C` and `M`. The
condition on the centered structures is the first axiom of the centered structure of `M`, so
the unit law fails without that axiom; and it fixes the centered structure of the regular
centered bimodule, since no twist of it is a unit (`exists_composite_regular_twist_iff`). -/
theorem exists_composite_regular_left (M : CenteredBimod C D) :
    ∃ c : Composite (regular C) M M,
      c.toComposite = BimodCatB.Composite.ofLeftAction M.toBimodCatB :=
  ⟨Composite.ofLeftAction M, rfl⟩

/-- The right unit law of the composition of centered bimodules: the right action presents a
centered bimodule `M` as the composite of `M` and the regular centered bimodule of `D`. The
condition on the centered structures is the second axiom of the centered structure of `M`, so
the unit law fails without that axiom. -/
theorem exists_composite_regular_right (M : CenteredBimod C D) :
    ∃ c : Composite M (regular D) M,
      c.toComposite = BimodCatB.Composite.ofRightAction M.toBimodCatB :=
  ⟨Composite.ofRightAction M, rfl⟩

/-- The left action presents the twist of `M` by `θ` as the composite of the regular centered
bimodule of `C` and `M` exactly when every `θ_p` acts on every object of `M` by the identity:
a composite of the underlying bimodules need not be a composite of centered bimodules. -/
theorem exists_composite_twist_iff (M : CenteredBimod C D) (θ : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] :
    (∃ c : Composite (regular C) M (M.twist θ),
      c.toComposite = BimodCatB.Composite.ofLeftAction M.toBimodCatB) ↔
      ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier),
        (θ.hom.app p).f ⊵ₗ m = 𝟙 ((C.functor.obj p).1 ⊙ₗ m) := by
  rw [Composite.exists_toComposite_eq_ofLeftAction_twist_iff]
  constructor
  · intro h p m
    have h1 := h p (𝟙_ C.carrier) m
    have h2 := MonoidalLeftAction.action_exchange (θ.hom.app p).f (λₗ[C.carrier] m).hom
    rw [h1, Category.id_comp] at h2
    have h3 : ((C.functor.obj p).1 ⊴ₗ (λₗ[C.carrier] m).hom) ≫ ((θ.hom.app p).f ⊵ₗ m) =
        ((C.functor.obj p).1 ⊴ₗ (λₗ[C.carrier] m).hom) ≫ 𝟙 _ := by
      rw [Category.comp_id]
      exact h2
    exact (cancel_epi ((C.functor.obj p).1 ⊴ₗ (λₗ[C.carrier] m).hom)).1 h3
  · intro h p c m
    exact h p (c ⊙ₗ m)

/-- The tensor product of `C` presents the twist by `θ` of the regular centered bimodule of
`C` as the composite of the regular centered bimodule with itself exactly when `θ` is the
identity: the centered structure of a composite is the one induced by the factors. -/
theorem exists_composite_regular_twist_iff (C : CentralAlg A B) (θ : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] :
    (∃ c : Composite (regular C) (regular C) ((regular C).twist θ),
      c.toComposite = BimodCatB.Composite.ofLeftAction (BimodCatB.regular C.toTensCat)) ↔
      ∀ p : A.carrier × B.bop.carrier, θ.hom.app p = 𝟙 (C.functor.obj p) :=
  Composite.exists_toComposite_eq_ofLeftAction_regular_twist_iff C θ

/-- The morphism `F_C (p) ⊙ₗ (m ⊠ n) ⟶ (m ⊠ n) ⊙ᵣ F_E (p)` induced by the centered
structures of `M` and `N` through a presentation `T` of the bimodule category of `Q` as a
composite: the left lineator, `η_{p,m} ⊠ n`, the balancing, `m ⊠ η_{p,n}` and the right
lineator. -/
noncomputable abbrev Composite.inducedCentering {M : CenteredBimod C D}
    {N : CenteredBimod D E} {Q : CenteredBimod C E}
    (T : BimodCatB.Composite M.toBimodCatB N.toBimodCatB Q.toBimodCatB)
    (p : A.carrier × B.bop.carrier) (m : M.carrier) (n : N.carrier) :
    (C.functor.obj p).1 ⊙ₗ (T.functor.functor.obj m).obj n ⟶
      (T.functor.functor.obj m).obj n ⊙ᵣ (E.functor.obj p).1 :=
  μₗ (T.functor.functor.flip.obj n) (C.functor.obj p).1 m ≫
    (T.functor.functor.map (M.centering p m).hom).app n ≫
      (T.functor.balancing m (D.functor.obj p).1 n).hom ≫
        (T.functor.functor.obj m).map (N.centering p n).hom ≫
          δᵣ (T.functor.functor.obj m) n (E.functor.obj p).1

/-- The centered structure of a composite is the only natural extension of its values on the
objects `m ⊠ n`: a natural transformation from `F_C (p) ⊙ₗ -` to `- ⊙ᵣ F_E (p)` on `Q` with
the values induced by the centered structures of `M` and `N` on these objects is the centered
structure of `Q` at `p`. -/
theorem Composite.natTrans_app_eq_centering {M : CenteredBimod C D} {N : CenteredBimod D E}
    {Q : CenteredBimod C E} (c : Composite M N Q) (p : A.carrier × B.bop.carrier)
    (ζ : (MonoidalLeftAction.curriedAction C.carrier Q.carrier).obj (C.functor.obj p).1 ⟶
      (MonoidalRightAction.curriedAction E.carrier Q.carrier).obj (E.functor.obj p).1)
    (hζ : ∀ (m : M.carrier) (n : N.carrier),
      ζ.app ((c.toComposite.functor.functor.obj m).obj n) =
        Composite.inducedCentering c.toComposite p m n)
    (q : Q.carrier) : ζ.app q = (Q.centering p q).hom :=
  c.centering_unique p ζ hζ q

/-- The centered structure of a composite is determined by the factors: two centered
bimodules on the same bimodule category that are composites of `M` and `N` through the same
presentation of the underlying bimodule category are equal. -/
theorem Composite.eq_of_toComposite_heq {M : CenteredBimod C D} {N : CenteredBimod D E}
    {Q Q' : CenteredBimod C E} (c : Composite M N Q) (c' : Composite M N Q')
    (hQ : Q.toBimodCatB = Q'.toBimodCatB) (hc : HEq c.toComposite c'.toComposite) : Q = Q' := by
  obtain ⟨X, η, hn, hl, hr, ht⟩ := Q
  obtain ⟨X', η', hn', hl', hr', ht'⟩ := Q'
  dsimp only at hQ
  subst hQ
  have hT := c.centering_eq
  have hT' := c'.centering_eq
  rw [← eq_of_heq hc] at hT'
  generalize c.toComposite = T at hT hT'
  have key : η = η' := by
    funext p q
    apply Iso.ext
    have := X.isLocallyPresentable
    let G : X.carrier ⥤ X.carrier :=
      (MonoidalLeftAction.curriedAction C.carrier X.carrier).obj (C.functor.obj p).1
    let G' : X.carrier ⥤ X.carrier :=
      (MonoidalRightAction.curriedAction E.carrier X.carrier).obj (E.functor.obj p).1
    have hG : IsCocontinuousLinear k G := X.leftAction_bilinear.1 _
    have hG' : IsCocontinuousLinear k G' := X.rightAction_bilinear.1 _
    let θ : G ⟶ G' :=
      { app := fun q => (η p q).hom
        naturality := fun q q' g => by
          have h := hn (𝟙 p) g
          simp only [CategoryTheory.Functor.map_id, Center.id_f, MonoidalLeftAction.id_actionHom,
            MonoidalRightAction.actionHom_id] at h
          exact h }
    let θ' : G ⟶ G' :=
      { app := fun q => (η' p q).hom
        naturality := fun q q' g => by
          have h := hn' (𝟙 p) g
          simp only [CategoryTheory.Functor.map_id, Center.id_f, MonoidalLeftAction.id_actionHom,
            MonoidalRightAction.actionHom_id] at h
          exact h }
    have hθ : θ = θ' :=
      T.isRelativeDeligneKellyProduct.natTrans_ext hG hG' θ θ' fun m n =>
        (hT p m n).trans (hT' p m n).symm
    exact congrArg (fun t => t.app q) hθ
  subst key
  rfl

/-- Composites exist and are unique: every presentation `c` of a bimodule category `P` as the
composite of the underlying bimodule categories of centered bimodules `M` and `N` underlies a
presentation of exactly one centered bimodule on `P` as the composite of `M` and `N`. -/
theorem Composite.existsUnique_toComposite_heq (M : CenteredBimod C D) (N : CenteredBimod D E)
    {P : BimodCatB C.toTensCat E.toTensCat}
    (c : BimodCatB.Composite M.toBimodCatB N.toBimodCatB P) :
    ∃! Q : CenteredBimod C E,
      ∃ c' : Composite M N Q, Q.toBimodCatB = P ∧ HEq c'.toComposite c := by
  refine ⟨CenteredBimod.ofBimodComposite M N c,
    ⟨Composite.ofBimodComposite M N c, rfl, HEq.rfl⟩, ?_⟩
  rintro Q ⟨c', hQ, hc⟩
  exact Composite.eq_of_toComposite_heq c' (Composite.ofBimodComposite M N c) hQ hc

/-- The left unit law as a characterisation: the left action presents a centered bimodule `Q`
on the bimodule category of `M` as the composite of the regular centered bimodule of `C` and
`M` exactly when `Q` is `M`. -/
theorem exists_composite_regular_left_iff (M Q : CenteredBimod C D) :
    (∃ c : Composite (regular C) M Q, Q.toBimodCatB = M.toBimodCatB ∧
        HEq c.toComposite (BimodCatB.Composite.ofLeftAction M.toBimodCatB)) ↔ Q = M := by
  constructor
  · rintro ⟨c, hQ, hc⟩
    exact Composite.eq_of_toComposite_heq c (Composite.ofLeftAction M) hQ hc
  · rintro rfl
    exact ⟨Composite.ofLeftAction Q, rfl, HEq.rfl⟩

/-- Composition remembers the centered structure of its first factor: the left action presents
the twist of `M` by `θ` as the composite of the twist of the regular centered bimodule of `C`
by `θ` and `M`. -/
theorem exists_composite_twist_regular (M : CenteredBimod C D) (θ : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] :
    ∃ c : Composite ((regular C).twist θ) M (M.twist θ),
      c.toComposite = BimodCatB.Composite.ofLeftAction M.toBimodCatB := by
  refine ⟨Composite.ofCenteringEq (BimodCatB.Composite.ofLeftAction M.toBimodCatB)
    fun p (c : C.carrier) m => ?_, rfl⟩
  change ((θ.hom.app p).f ⊵ₗ (c ⊙ₗ m)) ≫ (M.centering p (c ⊙ₗ m)).hom =
    (αₗ (C.functor.obj p).1 c m).inv ≫
      ((((θ.hom.app p).f ▷ c) ≫ ((C.functor.obj p).2.β c).hom) ⊵ₗ m) ≫
        (αₗ c (C.functor.obj p).1 m).hom ≫ (c ⊴ₗ (M.centering p m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso c m (D.functor.obj p).1).inv
  rw [M.centering_left, MonoidalLeftAction.actionHomLeft_action,
    MonoidalLeftAction.comp_actionHomLeft]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- For the representations of a commutative group and an element `g ≠ 1`, the tensor product
does not present the regular centered bimodule as the composite of its twist by `g` and
itself: the composite is the twist. -/
theorem not_exists_composite_twist_centralAut_regular (k : Type u) [Field k] {G : Type}
    [CommGroup G] {g : G} (hg : g ≠ 1) :
    ¬ ∃ c : Composite
        ((regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G))).twist
          (PrTensorLemmas.centralAut k g))
        (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)))
        (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G))),
      c.toComposite = BimodCatB.Composite.ofLeftAction (BimodCatB.regular
        (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)).toTensCat) := by
  rintro ⟨c, hc⟩
  obtain ⟨c', hc'⟩ := exists_composite_twist_regular
    (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)))
    (PrTensorLemmas.centralAut k g)
  exact twist_regular_centralAut_ne k hg
    (Composite.eq_of_toComposite_heq c' c rfl (heq_of_eq (hc'.trans hc.symm)))

/-- For the representations of a commutative group `G` and an element `g ≠ 1`, the tensor
product does not present the twist by the action of `g` of the regular centered bimodule as
the composite of the regular centered bimodule with itself. -/
theorem not_exists_composite_regular_twist_centralAut (k : Type u) [Field k] {G : Type}
    [CommGroup G] {g : G} (hg : g ≠ 1) :
    ¬ ∃ c : Composite (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)))
        (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)))
        ((regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G))).twist
          (PrTensorLemmas.centralAut k g)),
      c.toComposite = BimodCatB.Composite.ofLeftAction (BimodCatB.regular
        (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)).toTensCat) := by
  rw [exists_composite_regular_twist_iff]
  intro h
  exact PrTensorLemmas.centralAut_hom_ne_id k hg (NatTrans.ext (funext h))

end CenteredBimod

end PrTensor
