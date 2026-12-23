import Canon.Other.Proofs.Lemmas.QuantumGroup.PowerTwist

/-!
# Tensor powers of morphisms

The tensor powers of a morphism intertwine morphisms at neighbouring factors and at single factors
where the morphism intertwines them, and an isomorphism has isomorphisms as powers. The projection
of `Y^{⊗(m+1)}` on `L ⊗ Z^{⊗m}` followed by the inclusion is the product of the projections at the
single factors.

## Main definitions

* `Canon.WeightRepresentation.tensorPowerHom`, `Canon.WeightRepresentation.tensorPowerIso`

## Main results

* `Canon.WeightRepresentation.tensorPowerHom_comp_pairSeq`
* `Canon.WeightRepresentation.tensorPowerHom_comp_singleSeq`
* `Canon.WeightRepresentation.prefixRet_comp_prefixIncl`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {RD : RootDatum D X}
  {k : Type u} [CommRing k] {q : kˣ} {Y Y' Y'' : WeightRepresentation RD q}

/-- The tensor powers of a morphism. -/
def tensorPowerHom (f : Y ⟶ Y') : ∀ n, Y.tensorPower n ⟶ Y'.tensorPower n
  | 0 => 𝟙 _
  | n + 1 => tensorHom (tensorPowerHom f n) f

/-- The powers of a composite are the composites of the powers. -/
theorem tensorPowerHom_comp (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    ∀ n, tensorPowerHom (f ≫ g) n = tensorPowerHom f n ≫ tensorPowerHom g n
  | 0 => (Category.id_comp _).symm
  | n + 1 => (congrArg (tensorHom · (f ≫ g)) (tensorPowerHom_comp f g n)).trans
      (hom_ext (TensorProduct.map_comp _ _ _ _))

/-- The powers of the identity are identities. -/
theorem tensorPowerHom_id : ∀ n, tensorPowerHom (𝟙 Y) n = 𝟙 _
  | 0 => rfl
  | n + 1 => (congrArg (tensorHom · (𝟙 Y)) (tensorPowerHom_id n)).trans
      (hom_ext TensorProduct.map_id)

/-- The tensor powers of an isomorphism. -/
@[simps]
def tensorPowerIso (e : Y ≅ Y') (n : ℕ) : Y.tensorPower n ≅ Y'.tensorPower n where
  hom := tensorPowerHom e.hom n
  inv := tensorPowerHom e.inv n
  hom_inv_id := by rw [← tensorPowerHom_comp, e.hom_inv_id, tensorPowerHom_id]
  inv_hom_id := by rw [← tensorPowerHom_comp, e.inv_hom_id, tensorPowerHom_id]

variable {f : Y ⟶ Y'}

/-- An intertwining persists at the last two of three factors. -/
theorem conj_associator_intertwine {U U' : WeightRepresentation RD q} (e : U ⟶ U')
    {c : Y.tensor Y ⟶ Y.tensor Y} {c' : Y'.tensor Y' ⟶ Y'.tensor Y'}
    (h : tensorHom f f ≫ c' = c ≫ tensorHom f f) :
    tensorHom (tensorHom e f) f ≫
        (associator U' Y' Y').hom ≫ tensorHom (𝟙 U') c' ≫ (associator U' Y' Y').inv =
      ((associator U Y Y).hom ≫ tensorHom (𝟙 U) c ≫ (associator U Y Y).inv) ≫
        tensorHom (tensorHom e f) f := by
  have hn : tensorHom (tensorHom e f) f ≫ (associator U' Y' Y').hom =
      (associator U Y Y).hom ≫ tensorHom e (tensorHom f f) :=
    hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  have hm : tensorHom e (tensorHom f f) ≫ tensorHom (𝟙 U') c' =
      tensorHom (𝟙 U) c ≫ tensorHom e (tensorHom f f) :=
    hom_ext (TensorProduct.ext' fun p z => congrArg (e.toLinearMap p ⊗ₜ[k] ·)
      (congrArg (fun m => m.toLinearMap z) h))
  have hi : tensorHom e (tensorHom f f) ≫ (associator U' Y' Y').inv =
      (associator U Y Y).inv ≫ tensorHom (tensorHom e f) f :=
    (Iso.eq_inv_comp _).2 (by rw [← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id])
  rw [reassoc_of% hn, reassoc_of% hm, Category.assoc, Category.assoc, hi]

/-- The powers intertwine morphisms at neighbouring factors. -/
theorem tensorPowerHom_comp_pairSeq {c : Y.tensor Y ⟶ Y.tensor Y}
    {c' : Y'.tensor Y' ⟶ Y'.tensor Y'} (h : tensorHom f f ≫ c' = c ≫ tensorHom f f) :
    ∀ n i, tensorPowerHom f n ≫ pairSeq c' n i = pairSeq c n i ≫ tensorPowerHom f n
  | 0, i | 1, i => by
    rw [pairSeq, pairSeq, dif_neg (by omega), dif_neg (by omega)]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 2, i => by
    rcases lt_trichotomy i n with hi | rfl | hi
    · rw [pairSeq_succ c' (show i + 1 < n + 1 by omega),
        pairSeq_succ c (show i + 1 < n + 1 by omega)]
      exact hom_ext (TensorProduct.ext' fun a b => congrArg (· ⊗ₜ[k] f.toLinearMap b)
        (congrArg (fun m => m.toLinearMap a) (tensorPowerHom_comp_pairSeq h (n + 1) i)))
    · rw [show pairSeq c' (i + 2) i = (associator (Y'.tensorPower i) Y' Y').hom ≫
          tensorHom (𝟙 _) c' ≫ (associator (Y'.tensorPower i) Y' Y').inv from
        (dif_pos (by omega)).trans (dif_pos rfl),
        show pairSeq c (i + 2) i = (associator (Y.tensorPower i) Y Y).hom ≫
          tensorHom (𝟙 _) c ≫ (associator (Y.tensorPower i) Y Y).inv from
        (dif_pos (by omega)).trans (dif_pos rfl)]
      exact conj_associator_intertwine (tensorPowerHom f i) h
    · rw [pairSeq, pairSeq, dif_neg (by omega), dif_neg (by omega)]
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The powers intertwine morphisms at single factors. -/
theorem tensorPowerHom_comp_singleSeq {g : Y ⟶ Y} {g' : Y' ⟶ Y'} (h : f ≫ g' = g ≫ f) :
    ∀ n i, tensorPowerHom f n ≫ singleSeq g' n i = singleSeq g n i ≫ tensorPowerHom f n
  | 0, i => (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1, i => by
    rcases lt_trichotomy i n with hi | rfl | hi
    · rw [singleSeq_succ g' hi, singleSeq_succ g hi]
      exact hom_ext (TensorProduct.ext' fun a b => congrArg (· ⊗ₜ[k] f.toLinearMap b)
        (congrArg (fun m => m.toLinearMap a) (tensorPowerHom_comp_singleSeq h n i)))
    · rw [show singleSeq g' (i + 1) i = tensorHom (𝟙 _) g' from (dif_pos (by omega)).trans
          (powerSingle_succ_self g' i),
        show singleSeq g (i + 1) i = tensorHom (𝟙 _) g from (dif_pos (by omega)).trans
          (powerSingle_succ_self g i)]
      exact hom_ext (TensorProduct.ext' fun a b => congrArg
        ((tensorPowerHom f i).toLinearMap a ⊗ₜ[k] ·) (congrArg (fun m => m.toLinearMap b) h))
    · rw [singleSeq, singleSeq, dif_neg (by omega), dif_neg (by omega)]
      exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {L Z : WeightRepresentation RD q} (iL : L ⟶ Y) (iZ : Z ⟶ Y) (pL : Y ⟶ L) (pZ : Y ⟶ Z)

/-- The projection on `L ⊗ Z^{⊗m}` followed by the inclusion is the product of the projections at
the single factors. -/
theorem prefixRet_comp_prefixIncl : ∀ m, prefixRet pL pZ m ≫ prefixIncl iL iZ m =
    (List.ofFn fun j : Fin (m + 1) => singleSeq
      ((Fin.cons (pL ≫ iL) fun _ => pZ ≫ iZ : Fin (m + 1) → (Y ⟶ Y)) j) (m + 1) j).prod
  | 0 => by
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    refine (?_ : ((leftUnitor Y).hom ≫ pL ≫ (rightUnitor L).inv) ≫
      (rightUnitor L).hom ≫ iL ≫ (leftUnitor Y).inv = tensorHom (𝟙 _) (pL ≫ iL))
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    refine hom_ext (TensorProduct.ext' fun r y => ?_)
    show (1 : k) ⊗ₜ[k] iL.toLinearMap (pL.toLinearMap ((show k from r) • y)) =
      (show k from r) ⊗ₜ[k] iL.toLinearMap (pL.toLinearMap y)
    rw [map_smul, map_smul, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  | m + 1 => by
    have h : (List.ofFn fun j : Fin (m + 1) => singleSeq
        ((Fin.cons (pL ≫ iL) fun _ => pZ ≫ iZ : Fin (m + 2) → (Y ⟶ Y)) j.castSucc) (m + 2)
          j.castSucc).prod =
        tensorRightHom Y (Y.tensorPower (m + 1))
          (prefixRet pL pZ m ≫ prefixIncl iL iZ m) := by
      rw [prefixRet_comp_prefixIncl m, map_list_prod, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
      rw [Function.comp_apply, Fin.val_castSucc, singleSeq_succ _ j.isLt]
      cases j using Fin.cases <;> simp <;> rfl
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, h,
      show (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ from rfl, Fin.cons_succ,
      singleSeq, dif_pos (Fin.isLt _)]
    simp only [Fin.val_succ, Fin.val_last, powerSingle_succ_self]
    refine (?_ : (tensorHom (prefixRet pL pZ m) pZ ≫ (associator L (Z.tensorPower m) Z).hom) ≫
        (associator L (Z.tensorPower m) Z).inv ≫ tensorHom (prefixIncl iL iZ m) iZ =
      tensorHom (𝟙 _) (pZ ≫ iZ) ≫ tensorRightHom Y _ (prefixRet pL pZ m ≫ prefixIncl iL iZ m))
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact hom_ext (TensorProduct.ext' fun _ _ => rfl)

end Canon.WeightRepresentation

end
