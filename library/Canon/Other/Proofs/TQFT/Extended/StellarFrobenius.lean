import Canon.Other.Proofs.Algebra.MoritaBicategory.Frobenius
import Canon.Other.Proofs.Algebra.MoritaBicategory.StellarHom
import Canon.Other.Proofs.Lemmas.Algebra.MoritaBicategory.StellarHomLaws

/-!
# The bicategory of stellar separable symmetric Frobenius algebras

An object is a separable symmetric Frobenius algebra with a compatible stellar structure. A
1-morphism is a 1-morphism of stellar algebras whose Morita context is compatible with the Frobenius
structures, and a 2-morphism is a 2-morphism of stellar algebras. These form a bicategory
`Canon.StellarFrobenius k`, the algebraic side of the classification of unoriented extended field
theories in dimension two.
-/

open CategoryTheory Bicategory

universe u

namespace Canon

open Alg2

variable {k : Type u} [CommRing k]

/-- A stellar separable symmetric Frobenius algebra: an algebra with a symmetric Frobenius
structure, separable, and with a stellar structure compatible with the trace.

-/
structure StellarFrobenius (k : Type u) [CommRing k] where
  /-- The algebra. -/
  algebra : Alg2 k
  /-- The Frobenius structure. -/
  frobenius : FrobeniusTriple k algebra
  /-- The Frobenius structure is symmetric. -/
  isSymmetric : frobenius.IsSymmetric
  /-- The algebra is separable. -/
  isSeparable : IsSeparableAlgebra k algebra
  /-- The stellar structure. -/
  stellar : StellarStructure algebra
  /-- The stellar structure is compatible with the trace. -/
  compatible : stellar.IsCompatible frobenius

namespace StellarFrobenius

variable {W X Y Z : StellarFrobenius k}

/-- A 1-morphism of stellar separable symmetric Frobenius algebras: a 1-morphism of stellar
algebras whose Morita context is compatible with the Frobenius structures.


-/
structure Hom (X Y : StellarFrobenius k) extends StellarHom X.stellar Y.stellar where
  /-- The Morita context carries trace and copairing of the source to those of the target. -/
  frobenius_compatible :
    IsFrobeniusCompatible toStellarHom.context X.frobenius X.isSymmetric Y.frobenius

/-- The identity context is compatible with any symmetric Frobenius structure. -/
lemma Hom.id_compatible (X : StellarFrobenius k) :
    IsFrobeniusCompatible (StellarHom.id X.stellar).context X.frobenius X.isSymmetric
      X.frobenius :=
  (isFrobeniusCompatible_iff _ _ X.isSymmetric _).2 fun m n => by
    obtain ⟨a, rfl⟩ := (idElt X.algebra).surjective m
    obtain ⟨b, rfl⟩ := (idEltInv X.algebra).surjective n
    exact (congrArg X.frobenius.counit (counitPairing_id a b)).trans
      ((X.isSymmetric.trace a b).trans (congrArg X.frobenius.counit (unitPairing_id b a).symm))

/-- The identity 1-morphism. -/
noncomputable def Hom.id (X : StellarFrobenius k) : Hom X X where
  toStellarHom := StellarHom.id X.stellar
  frobenius_compatible := Hom.id_compatible X

/-- The composite of two 1-morphisms. -/
noncomputable def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  toStellarHom := f.toStellarHom.comp g.toStellarHom
  frobenius_compatible := f.frobenius_compatible.trans g.frobenius_compatible

noncomputable instance (X Y : StellarFrobenius k) : Category.{u} (Hom X Y) where
  Hom f g := StellarHom.Hom₂ f.toStellarHom g.toStellarHom
  id f := StellarHom.Hom₂.id f.toStellarHom
  comp α β := StellarHom.Hom₂.comp α β
  id_comp _ := StellarHom.Hom₂.ext_homIso (Category.id_comp _)
  comp_id _ := StellarHom.Hom₂.ext_homIso (Category.comp_id _)
  assoc _ _ _ := StellarHom.Hom₂.ext_homIso (Category.assoc _ _ _)

/-- Every 2-morphism is invertible. -/
noncomputable def isoOfHom₂ {f g : Hom X Y} (α : f ⟶ g) : f ≅ g where
  hom := α
  inv :=
    { iso := α.iso.symm
      comp_iso := by
        refine equivalenceIso_ext_hom fun z => ?_
        induction z using transferMk_induction with
        | zero => exact (map_zero _).trans (map_zero _).symm
        | add z z' hz hz' =>
          exact (map_add _ z z').trans ((congrArg₂ (· + ·) hz hz').trans (map_add _ z z').symm)
        | mk y m x =>
          refine (congrArg (app f.iso.homIso.hom)
            (app_transferCongr_homIso α.iso.symm y m x)).trans ?_
          refine (α.app_iso _ m _).symm.trans ?_
          exact congrArg₂ (fun a b => app g.iso.homIso.hom
              (transferMk g.context X.stellar.context a m b))
            (app_hom_app_inv α.iso.invIso y) (app_hom_app_inv α.iso.invIso x) }
  hom_inv_id := StellarHom.Hom₂.ext_homIso α.iso.homIso.hom_inv_id
  inv_hom_id := StellarHom.Hom₂.ext_homIso α.iso.homIso.inv_hom_id

/-- Rebracketing respects the isomorphisms with the context of the target. -/
lemma associator_comp_iso (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    (transferCongr (transAssoc f.context g.context h.context) W.stellar.context).trans
      (f.comp (g.comp h)).iso = ((f.comp g).comp h).iso :=
  StellarHom.transAssoc_comp_iso f.toStellarHom g.toStellarHom h.toStellarHom

/-- The left unitor respects the isomorphisms with the context of the target. -/
lemma leftUnitor_comp_iso (f : Hom X Y) :
    (transferCongr (transIdLeft f.context) X.stellar.context).trans f.iso =
      ((Hom.id X).comp f).iso :=
  StellarHom.transIdLeft_comp_iso f.toStellarHom

/-- The right unitor respects the isomorphisms with the context of the target. -/
lemma rightUnitor_comp_iso (f : Hom X Y) :
    (transferCongr (transIdRight f.context) X.stellar.context).trans f.iso =
      (f.comp (Hom.id Y)).iso :=
  StellarHom.transIdRight_comp_iso f.toStellarHom

/-- Whiskering on the left respects the isomorphisms with the context of the target. -/
lemma whiskerLeft_comp_iso (f : Hom X Y) {g g' : Hom Y Z} (β : g ⟶ g') :
    (transferCongr (β.iso.whiskerLeft f.context) X.stellar.context).trans (f.comp g').iso =
      (f.comp g).iso :=
  (StellarHom.Hom₂.whiskerLeft f.toStellarHom β).comp_iso

/-- Whiskering on the right respects the isomorphisms with the context of the target. -/
lemma whiskerRight_comp_iso {f f' : Hom X Y} (α : f ⟶ f') (g : Hom Y Z) :
    (transferCongr (α.iso.whiskerRight g.context) X.stellar.context).trans (f'.comp g).iso =
      (f.comp g).iso :=
  (StellarHom.Hom₂.whiskerRight α g.toStellarHom).comp_iso

/-- The associator. -/
noncomputable def associator (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    (f.comp g).comp h ≅ f.comp (g.comp h) :=
  isoOfHom₂
    { iso := transAssoc f.context g.context h.context
      comp_iso := associator_comp_iso f g h }

/-- The left unitor. -/
noncomputable def leftUnitor (f : Hom X Y) : (Hom.id X).comp f ≅ f :=
  isoOfHom₂
    { iso := transIdLeft f.context
      comp_iso := leftUnitor_comp_iso f }

/-- The right unitor. -/
noncomputable def rightUnitor (f : Hom X Y) : f.comp (Hom.id Y) ≅ f :=
  isoOfHom₂
    { iso := transIdRight f.context
      comp_iso := rightUnitor_comp_iso f }

/-- Stellar separable symmetric Frobenius algebras, their 1-morphisms and their 2-morphisms form a
bicategory: the one underlying Frob∗, in which Theorem 3.54 is stated.


-/
noncomputable instance underlyingBicategory : Bicategory.{u, u + 1} (StellarFrobenius k) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  homCategory _ _ := inferInstance
  whiskerLeft f _ _ β := ⟨β.iso.whiskerLeft f.context, whiskerLeft_comp_iso f β⟩
  whiskerRight α g := ⟨α.iso.whiskerRight g.context, whiskerRight_comp_iso α g⟩
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  whiskerLeft_id f g :=
    StellarHom.Hom₂.ext_homIso
      (whiskerLeft_id f.context.hom g.context.hom)
  whiskerLeft_comp f _ _ _ η θ :=
    StellarHom.Hom₂.ext_homIso
      (whiskerLeft_comp f.context.hom η.iso.homIso.hom θ.iso.homIso.hom)
  id_whiskerLeft η :=
    StellarHom.Hom₂.ext_homIso
      (id_whiskerLeft η.iso.homIso.hom)
  comp_whiskerLeft f g _ _ η :=
    StellarHom.Hom₂.ext_homIso
      (comp_whiskerLeft f.context.hom g.context.hom η.iso.homIso.hom)
  id_whiskerRight f g :=
    StellarHom.Hom₂.ext_homIso
      (id_whiskerRight f.context.hom g.context.hom)
  comp_whiskerRight η θ i :=
    StellarHom.Hom₂.ext_homIso
      (comp_whiskerRight η.iso.homIso.hom θ.iso.homIso.hom i.context.hom)
  whiskerRight_id η :=
    StellarHom.Hom₂.ext_homIso
      (whiskerRight_id η.iso.homIso.hom)
  whiskerRight_comp η g h :=
    StellarHom.Hom₂.ext_homIso
      (whiskerRight_comp η.iso.homIso.hom g.context.hom h.context.hom)
  whisker_assoc f _ _ η h :=
    StellarHom.Hom₂.ext_homIso
      (whisker_assoc f.context.hom η.iso.homIso.hom h.context.hom)
  whisker_exchange η θ :=
    StellarHom.Hom₂.ext_homIso
      (whisker_exchange η.iso.homIso.hom θ.iso.homIso.hom)
  pentagon f g h i :=
    StellarHom.Hom₂.ext_homIso
      (pentagon f.context.hom g.context.hom h.context.hom i.context.hom)
  triangle f g :=
    StellarHom.Hom₂.ext_homIso
      (triangle f.context.hom g.context.hom)

end StellarFrobenius

end Canon
