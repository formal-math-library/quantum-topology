/-
Tests for the functor of equivariantizations induced by a functor of braided G-crossed categories.
-/
import Canon.TensorCat.Gauging.EquivariantFunctor
import Canon.Lemmas.TensorCat.Gauging.TwistedIdentity
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapBraided
import Canon.Lemmas.TensorCat.Gauging.RepRestriction
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapRep

/-!
# Tests for the functoriality of the equivariantization

* On underlying objects and morphisms the functor of equivariantizations is the given functor.
* It is monoidal and braided with the structure maps of the given functor.
* An identity induces the identity and a composite the composite.
* The structure of an image is the only one compatible with `η`, and embedded representations
  go to embedded representations.
* The identity functor of the representations of a commutative group with trivial action, with
  `η_g` the action of `g`, changes the equivariant object with trivial structure on a
  representation on which an element acts non-trivially; on the sign line the value at `-1` is
  `-1`, and the character of the line as structure goes to the trivial one.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat.BraidedGCrossedFusion

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {X Y Z : BraidedGCrossedFusion.{w, w', v, u} k G}

/-- On underlying objects and morphisms the functor of equivariantizations is the given one. -/
theorem equivariantFunctor_forget (F : X ⟶ Y) :
    BraidedGCrossed.Hom.equivariantFunctor F ⋙ Equivariant.forget Y.crossed.action =
      Equivariant.forget X.crossed.action ⋙ F.functor :=
  rfl

/-- The monoidal structure of the functor of equivariantizations is that of the given functor. -/
theorem equivariantFunctor_μ (F : X ⟶ Y) (A B : Equivariant X.crossed.action) :
    (μ (BraidedGCrossed.Hom.equivariantFunctor F) A B).1 = μ F.functor A.obj B.obj :=
  rfl

/-- The functor of equivariantizations is braided: it carries the exchange of an object with an
equivariant object to the exchange of the images. -/
theorem equivariantFunctor_flipIso (F : X ⟶ Y) (A B : Equivariant X.crossed.action) :
    μ F.functor A.obj B.obj ≫ F.functor.map (X.crossed.flipIso A.obj B).hom =
      (Y.crossed.flipIso (F.functor.obj A.obj)
          ((BraidedGCrossed.Hom.equivariantFunctor F).obj B)).hom ≫
        μ F.functor B.obj A.obj :=
  haveI := F.isTensorFunctor.additive
  BraidedGCrossed.map_flipIso F.η_γ F.map_component F.map_braiding A.obj B

/-- The structure of the image of an equivariant object is `η_g⁻¹` followed by the image of the
structure of the object, and the unit map is that of the given functor. -/
theorem equivariantFunctor_values (F : X ⟶ Y) (A : Equivariant X.crossed.action) (g : G) :
    (((BraidedGCrossed.Hom.equivariantFunctor F).obj A).u g).hom =
        (F.η g).inv.app A.obj ≫ F.functor.map (A.u g).hom ∧
      (ε (BraidedGCrossed.Hom.equivariantFunctor F)).1 = ε F.functor :=
  ⟨rfl, rfl⟩

/-- An isomorphism is the structure at `g` of the image of `A` exactly when it makes the square
with `η_g` and the image of the structure of `A` commute: no other formula fits. -/
theorem equivariantFunctor_u_iff (F : X ⟶ Y) (A : Equivariant X.crossed.action) (g : G)
    (f : (Y.crossed.action.F g).obj (F.functor.obj A.obj) ⟶ F.functor.obj A.obj) :
    (F.η g).hom.app A.obj ≫ f = F.functor.map (A.u g).hom ↔
      f = (((BraidedGCrossed.Hom.equivariantFunctor F).obj A).u g).hom := by
  change _ ↔ f = (F.η g).inv.app A.obj ≫ F.functor.map (A.u g).hom
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h]
    exact ((F.η g).inv_hom_id_app_assoc A.obj f).symm
  · rw [h]
    exact (F.η g).hom_inv_id_app_assoc A.obj _

/-- The identity induces the identity, by identities on underlying objects. -/
theorem equivariantFunctor_id (X : BraidedGCrossedFusion.{w, w', v, u} k G) :
    ∃ e : BraidedGCrossed.Hom.equivariantFunctor (𝟙 X) ≅ 𝟭 (Equivariant X.crossed.action),
      ∀ A, (e.hom.app A).1 = 𝟙 A.obj :=
  ⟨NatIso.ofComponents (fun A => Equivariant.isoMk
      (X := (BraidedGCrossed.Hom.equivariantFunctor (𝟙 X)).obj A) (Y := A) (Iso.refl A.obj)
      fun g => by
        change (X.crossed.action.F g).map (𝟙 _) ≫ (A.u g).hom =
          ((𝟙 _ ≫ 𝟙 _) ≫ (A.u g).hom) ≫ 𝟙 _
        simp)
    fun f => Equivariant.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm),
    fun _ => rfl⟩

/-- A composite induces the composite, by identities on underlying objects. -/
theorem equivariantFunctor_comp (F : X ⟶ Y) (F' : Y ⟶ Z) :
    ∃ e : BraidedGCrossed.Hom.equivariantFunctor (F ≫ F') ≅
        BraidedGCrossed.Hom.equivariantFunctor F ⋙ BraidedGCrossed.Hom.equivariantFunctor F',
      ∀ A, (e.hom.app A).1 = 𝟙 (F'.functor.obj (F.functor.obj A.obj)) :=
  ⟨NatIso.ofComponents (fun A => Equivariant.isoMk
      (X := (BraidedGCrossed.Hom.equivariantFunctor (F ≫ F')).obj A)
      (Y := (BraidedGCrossed.Hom.equivariantFunctor F').obj
        ((BraidedGCrossed.Hom.equivariantFunctor F).obj A))
      (Iso.refl (F'.functor.obj (F.functor.obj A.obj))) fun g => by
        change (Z.crossed.action.F g).map (𝟙 _) ≫ (F'.η g).inv.app (F.functor.obj A.obj) ≫
            F'.functor.map ((F.η g).inv.app A.obj ≫ F.functor.map (A.u g).hom) =
          (((F'.η g).inv.app (F.functor.obj A.obj) ≫ F'.functor.map ((F.η g).inv.app A.obj)) ≫
            F'.functor.map (F.functor.map (A.u g).hom)) ≫ 𝟙 _
        simp)
    fun f => Equivariant.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm),
    fun _ => rfl⟩

/-- The functor of equivariantizations carries an embedding of the representations, `V` to
`V ⊗ 𝟙`, to one. -/
theorem equivariantFunctor_isRepEmbedding {k : Type w} [Field k] {G : Type w} [Group G]
    {X Y : BraidedGCrossedFusion.{w, w, v, u} k G} (F : X ⟶ Y)
    (ι : Rep.FinDim k G ⥤ Equivariant X.crossed.action) [ι.Monoidal]
    (hι : Equivariant.IsRepEmbedding ι) :
    Equivariant.IsRepEmbedding (ι ⋙ BraidedGCrossed.Hom.equivariantFunctor F) :=
  haveI := F.isTensorFunctor.additive
  haveI := F.isTensorFunctor.linear
  haveI := F.η_monoidal
  hι.comp_mapFunctor F.η_γ

end TensorCat.BraidedGCrossedFusion

namespace TensorCat.BraidedGCrossedFusion

open BraidedFusionContainingRep (centralIso)

variable {k : Type u} [Field k] {G : Type u} [CommGroup G] [Finite G] [NeZero (Nat.card G : k)]

/-- Where an element acts non-trivially, the twisted identity does not fix the trivial structure. -/
theorem isEmpty_iso_twisted_obj (V : Rep.FinDim k G) (g : G) (x : V.obj.V)
    (hx : V.obj.ρ g x ≠ x) :
    IsEmpty (withTrivialStructure V ≅
      (BraidedGCrossed.Hom.equivariantFunctor (twisted (k := k) (G := G))).obj
        (withTrivialStructure V)) := by
  refine ⟨fun e => ?_⟩
  have h := congrArg (fun f => f.hom.hom) (e.hom.2 g)
  have hj := congrArg (fun f => f.1.hom.hom) e.inv_hom_id
  obtain ⟨y, rfl⟩ : ∃ y, e.hom.1.hom.hom y = x :=
    ⟨e.inv.1.hom.hom x, DFunLike.congr_fun hj x⟩
  have h1 : V.obj.ρ g⁻¹ (e.hom.1.hom.hom y) = e.hom.1.hom.hom y := DFunLike.congr_fun h y
  refine hx ?_
  conv_lhs => rw [← h1]
  exact V.obj.ρ.self_inv_apply g _

/-- For the twisted identity the structure map of the image at `g` is the action of `g⁻¹`, which
is `η_g⁻¹`, followed by the structure map of the object at `g`. -/
theorem twisted_obj_u_apply (A : Equivariant (repTrivial k G).crossed.action) (g : G)
    (x : A.obj.obj.V) :
    (((BraidedGCrossed.Hom.equivariantFunctor (twisted (k := k) (G := G))).obj A).u g).hom.hom.hom
        x =
      (A.u g).hom.hom.hom (A.obj.obj.ρ g⁻¹ x) :=
  rfl

/-- On the sign line with trivial structure the image has the value `-1` at `-1` under the twisted
identity and the value `1` under the identity. -/
theorem twisted_and_id_obj_u_signRep :
    (((BraidedGCrossed.Hom.equivariantFunctor (twisted (k := ℚ) (G := ℤˣ))).obj
        (withTrivialStructure Gauging.signRep)).u (-1)).hom.hom.hom (1 : ℚ) = (-1 : ℚ) ∧
      (((BraidedGCrossed.Hom.equivariantFunctor (𝟙 (repTrivial ℚ ℤˣ))).obj
        (withTrivialStructure Gauging.signRep)).u (-1)).hom.hom.hom (1 : ℚ) = (1 : ℚ) := by
  refine ⟨?_, rfl⟩
  refine (twisted_obj_u_apply _ _ _).trans ?_
  change ((((-1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) = -1
  norm_num

/-- The sign line with its own character as equivariant structure. -/
def withSignStructure : Equivariant (repTrivial ℚ ℤˣ).crossed.action where
  obj := Gauging.signRep
  u g := (centralIso g fun h => mul_comm h g).app Gauging.signRep
  comm g h := ObjectProperty.hom_ext _ (Rep.hom_ext (by
    refine DFunLike.ext _ _ fun x => ?_
    change Gauging.signRep.obj.ρ g (Gauging.signRep.obj.ρ h x) =
      Gauging.signRep.obj.ρ (g * h) x
    rw [map_mul]; rfl))

/-- The twisted identity carries the sign line with its character to the sign line with the
trivial structure: the structure of the object is kept and followed by `η⁻¹`. -/
theorem twisted_obj_u_withSignStructure (g : ℤˣ) (x : ℚ) :
    (((BraidedGCrossed.Hom.equivariantFunctor (twisted (k := ℚ) (G := ℤˣ))).obj
        withSignStructure).u g).hom.hom.hom x = x :=
  Gauging.signRep.obj.ρ.self_inv_apply g x

/-- A functor with the identity as underlying functor may induce a functor of equivariantizations
that moves an object: the sign line. -/
theorem isEmpty_iso_twisted_signRep :
    IsEmpty (withTrivialStructure Gauging.signRep ≅
      (BraidedGCrossed.Hom.equivariantFunctor (twisted (k := ℚ) (G := ℤˣ))).obj
        (withTrivialStructure Gauging.signRep)) :=
  isEmpty_iso_twisted_obj Gauging.signRep (-1) (1 : ℚ) (by
    change (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) ≠ 1
    norm_num)

/-- The twisted identity and the identity, with one underlying functor, send the sign line with
trivial structure to different equivariant objects. -/
theorem twisted_obj_ne_id_obj_signRep :
    (BraidedGCrossed.Hom.equivariantFunctor (twisted (k := ℚ) (G := ℤˣ))).obj
        (withTrivialStructure Gauging.signRep) ≠
      (BraidedGCrossed.Hom.equivariantFunctor (𝟙 (repTrivial ℚ ℤˣ))).obj
        (withTrivialStructure Gauging.signRep) := by
  intro h
  obtain ⟨e, -⟩ := equivariantFunctor_id (repTrivial ℚ ℤˣ)
  exact isEmpty_iso_twisted_signRep.false
    ((e.app (withTrivialStructure Gauging.signRep)).symm ≪≫ eqToIso h.symm)

end TensorCat.BraidedGCrossedFusion

end
