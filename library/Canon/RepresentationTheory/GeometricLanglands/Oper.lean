import Canon.AlgebraicGeometry.Group.Torsor
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic


universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Derivation

variable {k A Ω : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup Ω] [Module A Ω]
  [Module k Ω] {Λ : Type*} [AddCommGroup Λ]

structure ConnOmegaTwist (d : Derivation k A Ω) (ρ : Λ →+ ℤ) where
  conn : (A ≃ₗ[A] Ω) → Λ →+ Ω
  conn_smul (u : Aˣ) (e : A ≃ₗ[A] Ω) (l : Λ) :
    conn ((LinearEquiv.smulOfUnit u).trans e) l = conn e l + ρ l • ((↑u⁻¹ : A) • d u)

end Derivation

section SquaringPushout

variable (M : Type*) [CommMonoid M] {Z : Type*} [CommGroup Z] (α : rootsOfUnity 2 M →* Z)

def squaringPushoutRel : Subgroup (Z × Mˣ) :=
  (α.prod ((rootsOfUnity 2 M).subtype.comp invMonoidHom)).range

abbrev SquaringPushout := (Z × Mˣ) ⧸ squaringPushoutRel M α

namespace SquaringPushout

def inl : Z →* SquaringPushout M α := (QuotientGroup.mk' _).comp (MonoidHom.inl Z Mˣ)

def inr : Mˣ →* SquaringPushout M α := (QuotientGroup.mk' _).comp (MonoidHom.inr Z Mˣ)

def proj : SquaringPushout M α →* Mˣ :=
  QuotientGroup.lift _ ((powMonoidHom 2).comp (MonoidHom.snd Z Mˣ)) <| by
    rintro _ ⟨ζ, rfl⟩
    change ((ζ : Mˣ)⁻¹) ^ 2 = 1
    rw [inv_pow, (mem_rootsOfUnity 2 _).mp ζ.2, inv_one]

end SquaringPushout

end SquaringPushout

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {Λ₁ Λ₂ : Over S} [GrpObj Λ₁] [GrpObj Λ₂] (φ : Λ₁ ⟶ Λ₂) [IsMonHom φ]
  (P : Over S) [RightActObj Λ₂ P]

structure TorsorLift [IsMonHom φ] where
  tot : Over S
  [rightActObj : RightActObj Λ₁ tot]
  isTorsor : IsTorsor Λ₁ tot
  toBase : tot ⟶ P
  act_comp {T : Over S} (x : T ⟶ tot) (b : T ⟶ Λ₁) :
    (lift x b ≫ RightActObj.act) ≫ toBase = lift (x ≫ toBase) (b ≫ φ) ≫ RightActObj.act

attribute [instance] TorsorLift.rightActObj

variable {φ P} in
@[ext]
structure TorsorLift.Hom (Q Q' : TorsorLift φ P) where
  hom : Q.tot ⟶ Q'.tot
  act_comp {T : Over S} (x : T ⟶ Q.tot) (b : T ⟶ Λ₁) :
    (lift x b ≫ RightActObj.act) ≫ hom = lift (x ≫ hom) b ≫ RightActObj.act
  hom_toBase : hom ≫ Q'.toBase = Q.toBase

variable {φ P} in
instance TorsorLift.category : Category (TorsorLift φ P) where
  Hom := TorsorLift.Hom
  id Q := ⟨𝟙 Q.tot, fun _ _ => by simp only [Category.comp_id],
    by simp only [Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun x b => by
      rw [← Category.assoc, f.act_comp, g.act_comp]
      simp only [Category.assoc], by
      rw [Category.assoc, g.hom_toBase, f.hom_toBase]⟩
  id_comp f := TorsorLift.Hom.ext (Category.id_comp f.hom)
  comp_id f := TorsorLift.Hom.ext (Category.comp_id f.hom)
  assoc f g h := TorsorLift.Hom.ext (Category.assoc f.hom g.hom h.hom)

end AlgebraicGeometry.Scheme

structure CentralGroupExtension (A Γ : Type u) [Group A] [Group Γ] where
  carrier : Type u
  [group : Group carrier]
  ext : GroupExtension A carrier Γ
  inl_mem_center (a : A) : ext.inl a ∈ Subgroup.center carrier

attribute [instance] CentralGroupExtension.group

structure ZFunctor {Z A Γ : Type u} [CommGroup Z] [Group A] [Group Γ] (C : Type*) [Category C]
    (act : Z →* End (𝟭 C)) (ζ : Z →* Γ) where
  obj : C → CentralGroupExtension A Γ
  map {c d : C} : (c ⟶ d) → (obj c).ext.Equiv (obj d).ext
  map_id (c : C) (x : (obj c).carrier) : map (𝟙 c) x = x
  map_comp {c d e : C} (f : c ⟶ d) (g : d ⟶ e) (x : (obj c).carrier) :
    map (f ≫ g) x = map g (map f x)
  map_act (c : C) (z : Z) (zhat x : (obj c).carrier) :
    (obj c).ext.rightHom zhat = ζ z → map ((act z).app c) x = zhat * x * zhat⁻¹
