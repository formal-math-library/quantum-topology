import Canon.Other.Proofs.Lemmas.LinearAlgebra.TensorPower.Snoc
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Category

/-!
# Tensor powers of a weight representation

The powers are bracketed from the left, `Z^{⊗(n+1)} = Z^{⊗n} ⊗ Z`. A morphism `Z ⊗ Z ⟶ Z ⊗ Z` acts
on two neighbouring factors and an endomorphism on one factor, by morphisms. As linear maps these
are the endomorphisms of places of the tensor power of the underlying module.

## Main definitions

* `Canon.WeightRepresentation.tensorPower`: the powers.
* `Canon.WeightRepresentation.powerPair`, `Canon.WeightRepresentation.powerSingle`: the morphisms.
* `Canon.WeightRepresentation.tensorPowerEquiv`: the comparison with the tensor power of modules.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} (Z : WeightRepresentation R q)

/-- The tensor powers, bracketed from the left. -/
def tensorPower : ℕ → WeightRepresentation R q
  | 0 => unit R q
  | n + 1 => tensor (tensorPower n) Z

/-- The comparison with the tensor power of the underlying module. -/
def tensorPowerEquiv : ∀ n, (Z.tensorPower n).space ≃ₗ[S] ⨂[S] _ : Fin n, Z.space
  | 0 => (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | n + 1 => (TensorProduct.congr (tensorPowerEquiv n) (LinearEquiv.refl S Z.space)).trans
      (tensorSnoc S Z.space n)

variable {Z}

/-- A morphism of `Z ⊗ Z` at the factors `i`, `i + 1`. -/
def powerPair (c : tensor Z Z ⟶ tensor Z Z) :
    ∀ (n i : ℕ), i + 1 < n → (Z.tensorPower n ⟶ Z.tensorPower n)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | 1, _, h => absurd h (by omega)
  | n + 2, i, h =>
    if e : i = n then
      (associator (Z.tensorPower n) Z Z).hom ≫ tensorHom (𝟙 (Z.tensorPower n)) c ≫
        (associator (Z.tensorPower n) Z Z).inv
    else tensorHom (powerPair c (n + 1) i (by omega)) (𝟙 Z)

/-- An endomorphism of `Z` at the factor `i`. -/
def powerSingle (f : Z ⟶ Z) : ∀ (n i : ℕ), i < n → (Z.tensorPower n ⟶ Z.tensorPower n)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h =>
    if e : i = n then tensorHom (𝟙 (Z.tensorPower n)) f
    else tensorHom (powerSingle f n i (by omega)) (𝟙 Z)

/-- A morphism at two neighbours is the endomorphism of these places. -/
theorem tensorPowerEquiv_powerPair (c : tensor Z Z ⟶ tensor Z Z) :
    ∀ (n i : ℕ) (h : i + 1 < n) (p p' : Fin n) (hp : p ≠ p'), (p : ℕ) = i → (p' : ℕ) = i + 1 →
      (Z.tensorPowerEquiv n).toLinearMap ∘ₗ (powerPair c n i h).toLinearMap =
        pairMap c.toLinearMap hp ∘ₗ (Z.tensorPowerEquiv n).toLinearMap
  | 0, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | 1, _, h, _, _, _, _, _ => absurd h (by omega)
  | n + 2, i, h, p, p', hp, hpi, hpi' => by
    rcases eq_or_ne i n with rfl | e
    · obtain rfl : p = (Fin.last i).castSucc := Fin.ext hpi
      obtain rfl : p' = Fin.last (i + 1) := Fin.ext hpi'
      have key := pairMap_tensorSnoc_last c.toLinearMap i hp
      have hd : powerPair c (i + 2) i h = (associator (Z.tensorPower i) Z Z).hom ≫
          tensorHom (𝟙 (Z.tensorPower i)) c ≫ (associator (Z.tensorPower i) Z Z).inv := dif_pos rfl
      rw [hd]
      refine TensorProduct.ext_threefold fun w x y => ?_
      have k := LinearMap.congr_fun key ((Z.tensorPowerEquiv i w ⊗ₜ x) ⊗ₜ y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
        LinearMap.lTensor_tmul, LinearMap.rTensor_tmul] at k
      refine Eq.trans ?_ k
      change tensorSnoc S Z.space (i + 1)
        (((tensorSnoc S Z.space i).toLinearMap ∘ₗ
            (Z.tensorPowerEquiv i).toLinearMap.rTensor Z.space).rTensor Z.space
          ((TensorProduct.assoc S _ _ _).symm (w ⊗ₜ c.toLinearMap (x ⊗ₜ y)))) = _
      obtain ⟨z, hz⟩ : ∃ z : Z.space ⊗[S] Z.space, c.toLinearMap (x ⊗ₜ y) = z := ⟨_, rfl⟩
      rw [hz]
      clear k hz
      induction z with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    · obtain ⟨p, rfl⟩ := Fin.exists_castSucc_eq.2 (show p ≠ Fin.last (n + 1) by
        rintro rfl; simp at hpi; omega)
      obtain ⟨p', rfl⟩ := Fin.exists_castSucc_eq.2 (show p' ≠ Fin.last (n + 1) by
        rintro rfl; simp at hpi'; omega)
      have hpq : p ≠ p' := fun e => hp (congrArg _ e)
      have hd : powerPair c (n + 2) i h = tensorHom (powerPair c (n + 1) i (by omega)) (𝟙 Z) :=
        dif_neg e
      rw [hd]
      refine TensorProduct.ext' fun w x => ?_
      have k := LinearMap.congr_fun (pairMap_tensorSnoc c.toLinearMap hpq)
        (Z.tensorPowerEquiv (n + 1) w ⊗ₜ x)
      have ih := LinearMap.congr_fun
        (tensorPowerEquiv_powerPair c (n + 1) i (by omega) p p' hpq hpi hpi') w
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul] at k ih
      rw [← ih] at k
      exact k

/-- An endomorphism at one factor is the endomorphism of this place. -/
theorem tensorPowerEquiv_powerSingle (f : Z ⟶ Z) :
    ∀ (n i : ℕ) (h : i < n),
      (Z.tensorPowerEquiv n).toLinearMap ∘ₗ (powerSingle f n i h).toLinearMap =
        PiTensorProduct.map (Pi.mulSingle ⟨i, h⟩ f.toLinearMap : Fin n → Module.End S Z.space) ∘ₗ
          (Z.tensorPowerEquiv n).toLinearMap
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    rcases eq_or_ne i n with rfl | e
    · have hd : powerSingle f (i + 1) i h = tensorHom (𝟙 (Z.tensorPower i)) f := dif_pos rfl
      rw [hd]
      refine TensorProduct.ext' fun w x => ?_
      exact LinearMap.congr_fun (map_mulSingle_tensorSnoc_last f.toLinearMap)
        (Z.tensorPowerEquiv i w ⊗ₜ x)
    · have hd : powerSingle f (n + 1) i h = tensorHom (powerSingle f n i (by omega)) (𝟙 Z) :=
        dif_neg e
      rw [hd]
      refine TensorProduct.ext' fun w x => ?_
      have k := LinearMap.congr_fun (map_mulSingle_tensorSnoc f.toLinearMap (⟨i, by omega⟩ : Fin n))
        (Z.tensorPowerEquiv n w ⊗ₜ x)
      have ih := LinearMap.congr_fun (tensorPowerEquiv_powerSingle f n i (by omega)) w
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul] at k ih
      rw [← ih] at k
      exact k

end Canon.WeightRepresentation

end
