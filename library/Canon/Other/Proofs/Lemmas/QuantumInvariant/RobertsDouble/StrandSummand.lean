import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.NaturalPowers

/-!
# Summands of tensor powers cut out by Temperley–Lieb idempotents

A tilting module that is cut out of the `n`-th tensor power of the natural module by a
Temperley–Lieb idempotent turns Temperley–Lieb morphisms into morphisms of tilting modules; these
compose, tensor and re-associate as in the Temperley–Lieb category, and the categorical trace is
the closure trace.

## Main definitions

* `Canon.NaturalPowers.StrandSummand`, `Canon.NaturalPowers.StrandSummand.hom`

## Main results

* `Canon.NaturalPowers.StrandSummand.hom_comp_hom`, `Canon.NaturalPowers.StrandSummand.tensor_hom`
* `Canon.NaturalPowers.StrandSummand.catTrace_hom`
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace Canon.NaturalPowers

open LusztigSpecialisation NaturalModule

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ}

attribute [local instance] NaturalModule.naturalModule NaturalModule.naturalScalarTower

/-- Re-bracketing three tensor powers. -/
theorem powerTensor_assoc (n m l : ℕ) :
    (powerTensor ζ n m).hom ▷ power ζ l ≫ (powerTensor ζ (n + m) l).hom ≫
        powerHom ζ (eqToHom (TL.of_congr (Nat.add_assoc n m l))) =
      (α_ (power ζ n) (power ζ m) (power ζ l)).hom ≫ power ζ n ◁ (powerTensor ζ m l).hom ≫
        (powerTensor ζ n (m + l)).hom := by
  refine tilting_hom_ext ζ (LinearMap.congr_fun
    ((((powerBasis ζ n).tensorProduct (powerBasis ζ m)).tensorProduct (powerBasis ζ l)).ext
      fun ⟨⟨s, t⟩, u⟩ => ?_))
  rw [Basis.tensorProduct_apply, Basis.tensorProduct_apply,
    powerHom_eqToHom ζ (Nat.add_assoc n m l)]
  show linMap ζ (eqToHom (congrArg (power ζ) (Nat.add_assoc n m l)))
      (linMap ζ (powerTensor ζ (n + m) l).hom
        (linMap ζ (powerTensor ζ n m).hom (powerBasis ζ n s ⊗ₜ[k] powerBasis ζ m t) ⊗ₜ[k]
          powerBasis ζ l u)) =
    linMap ζ (powerTensor ζ n (m + l)).hom
      (powerBasis ζ n s ⊗ₜ[k]
        linMap ζ (powerTensor ζ m l).hom (powerBasis ζ m t ⊗ₜ[k] powerBasis ζ l u))
  rw [powerTensor_hom_tmul, powerTensor_hom_tmul, powerTensor_hom_tmul, powerTensor_hom_tmul]
  have key : ∀ {p q : ℕ} (h : p = q) (v : Fin p → Fin 2),
      linMap ζ (eqToHom (congrArg (power ζ) h)) (powerBasis ζ p v) =
        powerBasis ζ q (v ∘ Fin.cast h.symm) := fun h v => by
    subst h
    rfl
  rw [key (Nat.add_assoc n m l), Fin.append_assoc]
  congr 1

/-- A tilting module cut out of a tensor power by a Temperley–Lieb idempotent. -/
structure StrandSummand (X : RankOneTilting ζ) (n : ℕ) where
  /-- The inclusion. -/
  incl : X ⟶ power ζ n
  /-- The projection. -/
  proj : power ζ n ⟶ X
  /-- The idempotent. -/
  idem : TLCat.of (loop ζ) n ⟶ TLCat.of (loop ζ) n
  incl_proj : incl ≫ proj = 𝟙 X
  proj_incl : proj ≫ incl = powerHom ζ idem

namespace StrandSummand

variable {X Y Z X' Y' : RankOneTilting ζ} {n m l n' m' : ℕ}

/-- The morphism of a Temperley–Lieb morphism between two summands. -/
def hom (S : StrandSummand X n) (T : StrandSummand Y m)
    (f : TLCat.of (loop ζ) n ⟶ TLCat.of (loop ζ) m) : X ⟶ Y :=
  S.incl ≫ powerHom ζ f ≫ T.proj

/-- The identity of a summand. -/
theorem hom_id (S : StrandSummand X n) : S.hom S (𝟙 _) = 𝟙 X := by
  rw [hom, powerHom_id, Category.id_comp, incl_proj]

/-- A composite passes through the idempotent in the middle. -/
theorem hom_comp_hom (S : StrandSummand X n) (T : StrandSummand Y m) (U : StrandSummand Z l)
    (f : TLCat.of (loop ζ) n ⟶ TLCat.of (loop ζ) m) (g : TLCat.of (loop ζ) m ⟶
        TLCat.of (loop ζ) l) :
    S.hom T f ≫ T.hom U g = S.hom U (f ≫ T.idem ≫ g) := by
  simp only [hom, powerHom_comp, ← T.proj_incl, Category.assoc]

/-- The tensor product of two summands. -/
def tensor (S : StrandSummand X n) (T : StrandSummand Y m) : StrandSummand (X ⊗ Y) (n + m) where
  incl := (S.incl ⊗ₘ T.incl) ≫ (powerTensor ζ n m).hom
  proj := (powerTensor ζ n m).inv ≫ (S.proj ⊗ₘ T.proj)
  idem := TL.tensorHom (loop ζ) S.idem T.idem
  incl_proj := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, incl_proj, incl_proj,
      id_tensorHom_id]
  proj_incl := by
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, proj_incl, proj_incl, powerHom_tensor,
      Iso.inv_hom_id_assoc]

/-- The idempotent of a tensor product of summands. -/
theorem tensor_idem (S : StrandSummand X n) (T : StrandSummand Y m) :
    (S.tensor T).idem = TL.tensorHom (loop ζ) S.idem T.idem := rfl

/-- Tensor products of morphisms are juxtapositions. -/
theorem tensor_hom (S : StrandSummand X n) (S' : StrandSummand X' n') (T : StrandSummand Y m)
    (T' : StrandSummand Y' m') (f : TLCat.of (loop ζ) n ⟶ TLCat.of (loop ζ) n')
    (g : TLCat.of (loop ζ) m ⟶ TLCat.of (loop ζ) m') :
    S.hom S' f ⊗ₘ T.hom T' g = (S.tensor T).hom (S'.tensor T') (TL.tensorHom (loop ζ) f g) := by
  show _ = ((S.incl ⊗ₘ T.incl) ≫ (powerTensor ζ n m).hom) ≫
    powerHom ζ (TL.tensorHom (loop ζ) f g) ≫ (powerTensor ζ n' m').inv ≫ (S'.proj ⊗ₘ T'.proj)
  rw [Category.assoc, ← reassoc_of% powerHom_tensor ζ f g, Iso.hom_inv_id_assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  rfl

/-- Re-bracketing a triple tensor product of summands. -/
theorem incl_assoc (S : StrandSummand X n) (T : StrandSummand Y m) (U : StrandSummand Z l) :
    ((S.tensor T).tensor U).incl ≫ powerHom ζ (eqToHom (TL.of_congr (Nat.add_assoc n m l))) =
      (α_ X Y Z).hom ≫ (S.tensor (T.tensor U)).incl := by
  simp only [tensor, Category.assoc]
  rw [show ((S.incl ⊗ₘ T.incl) ≫ (powerTensor ζ n m).hom) ⊗ₘ U.incl =
      ((S.incl ⊗ₘ T.incl) ⊗ₘ U.incl) ≫ (powerTensor ζ n m).hom ▷ power ζ l by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id],
    show S.incl ⊗ₘ ((T.incl ⊗ₘ U.incl) ≫ (powerTensor ζ m l).hom) =
      (S.incl ⊗ₘ (T.incl ⊗ₘ U.incl)) ≫ power ζ n ◁ (powerTensor ζ m l).hom by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]]
  simp only [Category.assoc]
  rw [powerTensor_assoc, associator_naturality_assoc]

/-- The associator between summands. -/
theorem associator_hom_eq (S : StrandSummand X n) (T : StrandSummand Y m) (U : StrandSummand Z l) :
    (α_ X Y Z).hom = ((S.tensor T).tensor U).hom (S.tensor (T.tensor U))
      (eqToHom (TL.of_congr (Nat.add_assoc n m l))) := by
  rw [hom, ← Category.assoc, incl_assoc, Category.assoc, incl_proj, Category.comp_id]

/-- The inverse associator between summands. -/
theorem associator_inv_eq (S : StrandSummand X n) (T : StrandSummand Y m) (U : StrandSummand Z l) :
    (α_ X Y Z).inv = (S.tensor (T.tensor U)).hom ((S.tensor T).tensor U)
      (eqToHom (TL.of_congr (Nat.add_assoc n m l).symm)) := by
  rw [← cancel_epi (α_ X Y Z).hom, Iso.hom_inv_id, hom, ← Category.assoc, ← incl_assoc,
    Category.assoc, ← Category.assoc (powerHom ζ _) (powerHom ζ _), ← powerHom_comp,
    eqToHom_trans, eqToHom_refl, powerHom_id,
    Category.id_comp, incl_proj]

/-- A tensor product with an identity. -/
theorem whiskerLeft_hom (S : StrandSummand X n) (T : StrandSummand Y m) (T' : StrandSummand Y' m')
    (g : TLCat.of (loop ζ) m ⟶ TLCat.of (loop ζ) m') :
    X ◁ T.hom T' g = (S.tensor T).hom (S.tensor T') (TL.tensorHom (loop ζ) (𝟙 _) g) := by
  rw [← tensor_hom, hom_id, id_tensorHom]

/-- A tensor product with an identity on the other side. -/
theorem whiskerRight_hom (S : StrandSummand X n) (S' : StrandSummand X' n')
    (T : StrandSummand Y m) (f : TLCat.of (loop ζ) n ⟶ TLCat.of (loop ζ) n') :
    S.hom S' f ▷ Y = (S.tensor T).hom (S'.tensor T) (TL.tensorHom (loop ζ) f (𝟙 _)) := by
  rw [← tensor_hom, hom_id, tensorHom_id]

attribute [local instance] rankOneRightRigid rankOnePivotal

/-- The trace of the morphism of an endomorphism is a closure trace. -/
theorem catTrace_hom (S : StrandSummand X n) (f : TLCat.of (loop ζ) n ⟶ TLCat.of (loop ζ) n) :
    catTrace (S.hom S f) =
      ((-1) ^ n * TL.closureTrace (f ≫ S.idem)) • 𝟙 (𝟙_ (RankOneTilting ζ)) := by
  rw [hom, catTrace_comp_comm, Category.assoc, proj_incl, ← powerHom_comp, catTrace_powerHom]

end StrandSummand

end Canon.NaturalPowers

end
