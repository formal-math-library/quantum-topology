/-
The vertical composition of centered bimodule categories between central algebras.
-/
import Canon.Lemmas.PrTensor.BalancedCentering
import Canon.PrTensor.Centered

/-!
# Composition of centered bimodules

Let `M` be a centered bimodule category between central algebras `C` and `D`, and `N` one
between `D` and `E`. A relative Deligne–Kelly tensor product `M ⊠_D N` of the underlying
bimodule categories carries exactly one natural family `F_C (p) ⊙ₗ q ≅ q ⊙ᵣ F_E (p)` that is,
on the objects `m ⊠ n`, the centered structure of `M`, the balancing and the centered
structure of `N`; it satisfies the axioms of a centered structure, which hold on these
objects. This gives the vertical composition of 2-morphisms of the Morita theory of braided
tensor categories.

* `PrTensor.CenteredBimod.ofBimodComposite M N c`: the relative tensor product presented by
  `c`, with this centered structure.
* `PrTensor.CenteredBimod.Composite M N Q`: a presentation of `Q` as this composite.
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

variable {C D E : CentralAlg A B}

/-- The centered structure of a centered bimodule category is natural in the object acted
on. -/
theorem actionHomRight_comp_centering (M : CenteredBimod C D) (p : A.carrier × B.bop.carrier)
    {m m' : M.carrier} (g : m ⟶ m') :
    ((C.functor.obj p).1 ⊴ₗ g) ≫ (M.centering p m').hom =
      (M.centering p m).hom ≫ (g ⊵ᵣ (D.functor.obj p).1) := by
  have hC : (C.functor.map (𝟙 p)).f = 𝟙 (C.functor.obj p).1 :=
    congrArg Center.Hom.f (C.functor.map_id p)
  have hD : (D.functor.map (𝟙 p)).f = 𝟙 (D.functor.obj p).1 :=
    congrArg Center.Hom.f (D.functor.map_id p)
  have h := M.centering_naturality (𝟙 p) g
  rw [hC, hD, MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at h
  exact h

/-- The centered structure of a centered bimodule category is natural in the acting pair. -/
theorem actionHomLeft_comp_centering (M : CenteredBimod C D) {p p' : A.carrier × B.bop.carrier}
    (f : p ⟶ p') (m : M.carrier) :
    ((C.functor.map f).f ⊵ₗ m) ≫ (M.centering p' m).hom =
      (M.centering p m).hom ≫ (m ⊴ᵣ (D.functor.map f).f) := by
  have h := M.centering_naturality f (𝟙 m)
  rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h
  exact h

section RelativeProduct

variable (M : CenteredBimod C D) (N : CenteredBimod D E) {P : BimodCatB C.toTensCat E.toTensCat}
  (c : BimodCatB.Composite M.toBimodCatB N.toBimodCatB P) (p : A.carrier × B.bop.carrier)

/-- On a presentation `c` of `P` as the relative Deligne–Kelly tensor product `M ⊠_D N`, a
family `t` of isomorphisms `F_C (p) ⊙ₗ q ≅ q ⊙ᵣ F_E (p)`, indexed by all objects `q` of `P`,
is induced from `M` and `N` when it is natural in `q` and is, at each `m ⊠ n`, the composite
`F_C (p) ⊙ₗ (m ⊠ n) ≅ (F_C (p) ⊙ₗ m) ⊠ n ≅ (m ⊙ᵣ F_D (p)) ⊠ n ≅ m ⊠ (F_D (p) ⊙ₗ n) ≅
m ⊠ (n ⊙ᵣ F_E (p)) ≅ (m ⊠ n) ⊙ᵣ F_E (p)` of the left lineator, the centered structure of
`M`, the balancing, the centered structure of `N` and the right lineator. -/
def Composite.IsCenteringExtension
    (t : ∀ q : P.carrier, (C.functor.obj p).1 ⊙ₗ q ≅ q ⊙ᵣ (E.functor.obj p).1) : Prop :=
  (∀ {q q' : P.carrier} (f : q ⟶ q'), ((C.functor.obj p).1 ⊴ₗ f) ≫ (t q').hom =
      (t q).hom ≫ (f ⊵ᵣ (E.functor.obj p).1)) ∧
    ∀ (m : M.carrier) (n : N.carrier), (t ((c.functor.functor.obj m).obj n)).hom =
      μₗ (c.functor.functor.flip.obj n) (C.functor.obj p).1 m ≫
        (c.functor.functor.map (M.centering p m).hom).app n ≫
          (c.functor.balancing m (D.functor.obj p).1 n).hom ≫
            (c.functor.functor.obj m).map (N.centering p n).hom ≫
              δᵣ (c.functor.functor.obj m) n (E.functor.obj p).1

/-- The formula on the objects `m ⊠ n` extends to exactly one natural family of isomorphisms
on all of `M ⊠_D N`. -/
theorem Composite.existsUnique_isCenteringExtension :
    ∃! t, Composite.IsCenteringExtension M N c p t := by
  obtain ⟨t, ht⟩ :=
    PrTensorLemmas.exists_iso_eq_pureCentering c.bimoduleStructure.2
      c.isRelativeDeligneKellyProduct (fun x => P.leftAction_bilinear.1 x)
      (fun z => P.rightAction_bilinear.1 z) (fun d => ((D.functor.obj p).2.β d).hom)
      (M.centering p) (fun f => M.actionHomRight_comp_centering p f) (M.centering_right p)
      (N.centering p) (fun g => N.actionHomRight_comp_centering p g)
      (fun d n => N.centering_left p d n)
  refine ⟨t, ht, fun t' ht' => funext fun q => Iso.ext ?_⟩
  have := P.isLocallyPresentable
  let G : P.carrier ⥤ P.carrier :=
    (MonoidalLeftAction.curriedAction C.carrier P.carrier).obj (C.functor.obj p).1
  let G' : P.carrier ⥤ P.carrier :=
    (MonoidalRightAction.curriedAction E.carrier P.carrier).obj (E.functor.obj p).1
  let θ : G ⟶ G' := { app := fun q => (t q).hom, naturality := fun _ _ f => ht.1 f }
  let θ' : G ⟶ G' := { app := fun q => (t' q).hom, naturality := fun _ _ f => ht'.1 f }
  have h : θ' = θ :=
    c.isRelativeDeligneKellyProduct.natTrans_ext (G := G) (G' := G')
      (P.leftAction_bilinear.1 _) (P.rightAction_bilinear.1 _) θ' θ
      fun m n => (ht'.2 m n).trans (ht.2 m n).symm
  exact congrArg (fun α => α.app q) h

/-- The composite centered structure at `p`: the one natural family of isomorphisms
`F_C (p) ⊙ₗ q ≅ q ⊙ᵣ F_E (p)` on `M ⊠_D N` with the given values on the objects `m ⊠ n`. -/
noncomputable def Composite.centeringOfBimodComposite (q : P.carrier) :
    (C.functor.obj p).1 ⊙ₗ q ≅ q ⊙ᵣ (E.functor.obj p).1 :=
  (Composite.existsUnique_isCenteringExtension M N c p).choose q

/-- The composite centered structure is natural in the object acted on. -/
theorem Composite.actionHomRight_comp_centeringOfBimodComposite {q q' : P.carrier}
    (f : q ⟶ q') :
    ((C.functor.obj p).1 ⊴ₗ f) ≫ (Composite.centeringOfBimodComposite M N c p q').hom =
      (Composite.centeringOfBimodComposite M N c p q).hom ≫ (f ⊵ᵣ (E.functor.obj p).1) :=
  (Composite.existsUnique_isCenteringExtension M N c p).choose_spec.1.1 f

/-- The composite centered structure on the objects `m ⊠ n`. -/
theorem Composite.centeringOfBimodComposite_pure (m : M.carrier) (n : N.carrier) :
    (Composite.centeringOfBimodComposite M N c p ((c.functor.functor.obj m).obj n)).hom =
      μₗ (c.functor.functor.flip.obj n) (C.functor.obj p).1 m ≫
        (c.functor.functor.map (M.centering p m).hom).app n ≫
          (c.functor.balancing m (D.functor.obj p).1 n).hom ≫
            (c.functor.functor.obj m).map (N.centering p n).hom ≫
              δᵣ (c.functor.functor.obj m) n (E.functor.obj p).1 :=
  (Composite.existsUnique_isCenteringExtension M N c p).choose_spec.1.2 m n

/-- The relative tensor product `P = M ⊠_D N` of the underlying bimodule categories, presented
by `c`, as a centered bimodule category: for each `p` its centered structure is the one
natural extension of the composite on the objects `m ⊠ n`. The axioms of a centered structure
hold because they hold on these objects. -/
noncomputable def ofBimodComposite : CenteredBimod C E where
  toBimodCatB := P
  centering p q := Composite.centeringOfBimodComposite M N c p q
  centering_naturality {p p' q q'} f g :=
    PrTensorLemmas.actionHom_comp_eq (C.functor.map f).f (E.functor.map f).f g
      (Composite.centeringOfBimodComposite M N c p q).hom
      (Composite.centeringOfBimodComposite M N c p' q).hom
      (Composite.centeringOfBimodComposite M N c p' q').hom
      (PrTensorLemmas.naturality_obj_of_pureCentering c.isRelativeDeligneKellyProduct
        (fun x => P.leftAction_bilinear.1 x) (fun z => P.rightAction_bilinear.1 z)
        (C.functor.map f).f (D.functor.map f).f (E.functor.map f).f
        (fun m => (M.centering p m).hom) (fun m => (M.centering p' m).hom)
        (fun m => M.actionHomLeft_comp_centering f m)
        (fun n => (N.centering p n).hom) (fun n => (N.centering p' n).hom)
        (fun n => N.actionHomLeft_comp_centering f n)
        (fun q => (Composite.centeringOfBimodComposite M N c p q).hom)
        (fun g => Composite.actionHomRight_comp_centeringOfBimodComposite M N c p g)
        (fun m n => Composite.centeringOfBimodComposite_pure M N c p m n)
        (fun q => (Composite.centeringOfBimodComposite M N c p' q).hom)
        (fun g => Composite.actionHomRight_comp_centeringOfBimodComposite M N c p' g)
        (fun m n => Composite.centeringOfBimodComposite_pure M N c p' m n) q)
      (Composite.actionHomRight_comp_centeringOfBimodComposite M N c p' g)
  centering_left p x q :=
    PrTensorLemmas.left_of_pureCentering c.bimoduleStructure.2 c.isRelativeDeligneKellyProduct
      (fun x => P.leftAction_bilinear.1 x) (fun z => P.rightAction_bilinear.1 z)
      ((C.functor.obj p).2.β x).hom (fun m => (M.centering p m).hom)
      (fun m => M.centering_left p x m) (fun n => (N.centering p n).hom)
      (fun q => (Composite.centeringOfBimodComposite M N c p q).hom)
      (fun g => Composite.actionHomRight_comp_centeringOfBimodComposite M N c p g)
      (fun m n => Composite.centeringOfBimodComposite_pure M N c p m n) q
  centering_right p q e :=
    PrTensorLemmas.right_of_pureCentering c.bimoduleStructure.2 c.isRelativeDeligneKellyProduct
      (fun x => P.leftAction_bilinear.1 x) (fun z => P.rightAction_bilinear.1 z)
      ((E.functor.obj p).2.β e).hom (fun m => (M.centering p m).hom)
      (fun n => (N.centering p n).hom) (fun n => N.centering_right p n e)
      (fun q => (Composite.centeringOfBimodComposite M N c p q).hom)
      (fun g => Composite.actionHomRight_comp_centeringOfBimodComposite M N c p g)
      (fun m n => Composite.centeringOfBimodComposite_pure M N c p m n) q
  centering_tensor p p' q :=
    PrTensorLemmas.tensor_of_pureCentering c.bimoduleStructure.2
      c.isRelativeDeligneKellyProduct
      (fun x => P.leftAction_bilinear.1 x) (fun z => P.rightAction_bilinear.1 z)
      (δ C.functor p p').f (μ D.functor p p').f (δ D.functor p p').f
      (congrArg Center.Hom.f (Functor.Monoidal.μ_δ D.functor p p')) (μ E.functor p p').f
      (fun m => (M.centering p m).hom) (fun m => (M.centering p' m).hom)
      (fun m => (M.centering (p ⊗ p') m).hom) (fun m => M.centering_tensor p p' m)
      (fun n => (N.centering p n).hom) (fun n => (N.centering p' n).hom)
      (fun n => (N.centering (p ⊗ p') n).hom) (fun n => N.centering_tensor p p' n)
      (fun q => (Composite.centeringOfBimodComposite M N c p q).hom)
      (fun g => Composite.actionHomRight_comp_centeringOfBimodComposite M N c p g)
      (fun m n => Composite.centeringOfBimodComposite_pure M N c p m n)
      (fun q => (Composite.centeringOfBimodComposite M N c p' q).hom)
      (fun g => Composite.actionHomRight_comp_centeringOfBimodComposite M N c p' g)
      (fun m n => Composite.centeringOfBimodComposite_pure M N c p' m n)
      (fun q => (Composite.centeringOfBimodComposite M N c (p ⊗ p') q).hom)
      (fun g => Composite.actionHomRight_comp_centeringOfBimodComposite M N c (p ⊗ p') g)
      (fun m n => Composite.centeringOfBimodComposite_pure M N c (p ⊗ p') m n) q

end RelativeProduct

/-- The composition of the centered bimodule categories `M`, between `C` and `D`, and `N`,
between `D` and `E`, with value `Q`: a presentation of the bimodule category of `Q` as the
relative Deligne–Kelly tensor product `M ⊠_D N` such that `Q` is that bimodule category with
the centered structure built from those of `M` and `N`. At `m ⊠ n` this structure is the left
lineator, `η^M ⊠ n`, the balancing, `m ⊠ η^N` and the right lineator; it exists on all of
`M ⊠_D N`, and it is the only natural extension of these values. This is the vertical
composition of 2-morphisms of the Morita theory of braided tensor categories.

Convention: the product `M ⊠_D N` is determined up to equivalence, so it is taken through a presentation, a `D`-balanced functor from `M × N` with the universal property; the braided tensor category acting is `A ⊠ Bᵇᵒᵖ`, given on the pairs `(a, b)`.

See more: brochier-jordan-snyder-dualizability p.42 -/
structure Composite (M : CenteredBimod C D) (N : CenteredBimod D E) (Q : CenteredBimod C E)
    where
  /-- The underlying presentation as a relative Deligne–Kelly tensor product. -/
  toComposite : BimodCatB.Composite M.toBimodCatB N.toBimodCatB Q.toBimodCatB
  /-- `Q` is the relative tensor product with the centered structure built from `M` and `N`. -/
  eq_ofBimodComposite : Q = ofBimodComposite M N toComposite

/-- The centered structure of a composite at `m ⊠ n`. -/
theorem Composite.centering_eq {M : CenteredBimod C D} {N : CenteredBimod D E}
    {Q : CenteredBimod C E} (c : Composite M N Q) (p : A.carrier × B.bop.carrier)
    (m : M.carrier) (n : N.carrier) :
    (Q.centering p ((c.toComposite.functor.functor.obj m).obj n)).hom =
      μₗ (c.toComposite.functor.functor.flip.obj n) (C.functor.obj p).1 m ≫
        (c.toComposite.functor.functor.map (M.centering p m).hom).app n ≫
          (c.toComposite.functor.balancing m (D.functor.obj p).1 n).hom ≫
            (c.toComposite.functor.functor.obj m).map (N.centering p n).hom ≫
              δᵣ (c.toComposite.functor.functor.obj m) n (E.functor.obj p).1 := by
  obtain ⟨T, hT⟩ := c
  obtain ⟨P, η, _, _, _, _⟩ := Q
  have hη : η = fun p q => Composite.centeringOfBimodComposite M N T p q :=
    eq_of_heq (CenteredBimod.mk.inj hT).2
  dsimp only at T hη ⊢
  subst hη
  exact Composite.centeringOfBimodComposite_pure M N T p m n

/-- To show that `Q` is a composite it is enough to compare centered structures on the objects
`m ⊠ n`, since a natural extension from these is unique. -/
def Composite.ofCenteringEq {M : CenteredBimod C D} {N : CenteredBimod D E}
    {Q : CenteredBimod C E}
    (T : BimodCatB.Composite M.toBimodCatB N.toBimodCatB Q.toBimodCatB)
    (h : ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier) (n : N.carrier),
      (Q.centering p ((T.functor.functor.obj m).obj n)).hom =
        μₗ (T.functor.functor.flip.obj n) (C.functor.obj p).1 m ≫
          (T.functor.functor.map (M.centering p m).hom).app n ≫
            (T.functor.balancing m (D.functor.obj p).1 n).hom ≫
              (T.functor.functor.obj m).map (N.centering p n).hom ≫
                δᵣ (T.functor.functor.obj m) n (E.functor.obj p).1) : Composite M N Q where
  toComposite := T
  eq_ofBimodComposite := by
    have key : ∀ p, Q.centering p = Composite.centeringOfBimodComposite M N T p := fun p =>
      (Composite.existsUnique_isCenteringExtension M N T p).choose_spec.2 (Q.centering p)
        ⟨fun f => Q.actionHomRight_comp_centering p f, h p⟩
    obtain ⟨P, η, _, _, _, _⟩ := Q
    dsimp only at T h key ⊢
    obtain rfl : η = fun p q => Composite.centeringOfBimodComposite M N T p q :=
      funext key
    rfl

end CenteredBimod

end PrTensor
