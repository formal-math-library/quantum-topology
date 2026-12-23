import Canon.Other.Proofs.Lemmas.LinearAlgebra.TensorPower.Cons
import Canon.Other.Proofs.Lemmas.QuantumGroup.HopfLinkTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredConjugation

/-!
# Lines of tilting modules inside tensor powers of their sum

A line of objects of a category of modules lies in the tensor power of a module that receives
each of them. When the braiding is that of the R-matrix, a crossing at two places of the line is
the flip after the R-matrix at those places of the power.

## Main definitions

* `Canon.LusztigSpecialisation.toPower`, `Canon.LusztigSpecialisation.fromPower`: the line in the
  power and back.

## Main results

* `Canon.LusztigSpecialisation.pairMap_comp_toPower`: a crossing is the R-matrix at two places.
* `Canon.LusztigSpecialisation.fromPower_toPower`
-/

noncomputable section

open TensorProduct CategoryTheory MonoidalCategory

namespace Canon.LusztigSpecialisation

open SlicedTangle (swapAt length_swapAt)
open BraidLine (cross)

universe u w

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type w} [Field k] [CharZero k]
  {ζ s : kˣ} {word : List I}
  (P : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ))) [P.IsMonoidal]
  {α : Type*} (f : α → P.FullSubcategory)
  {M : Type*} [AddCommGroup M] [Module k M]

/-- The line inside the power, the object at each place by its map; zero unless the lengths
agree. -/
def toPower (ι : ∀ a, (f a).obj →ₗ[k] M) :
    ∀ (n : ℕ) (L : List α), (tensorList f L).obj →ₗ[k] ⨂[k] _ : Fin n, M
  | 0, [] => show k →ₗ[k] ⨂[k] _ : Fin 0, M from
      LinearMap.toSpanSingleton k _ (PiTensorProduct.tprod k Fin.elim0)
  | n + 1, a :: L => show (f a).obj ⊗[k] (tensorList f L).obj →ₗ[k] ⨂[k] _ : Fin (n + 1), M from
      consTensor n ∘ₗ TensorProduct.map (ι a) (toPower ι n L)
  | 0, _ :: _ => 0
  | _ + 1, [] => 0

/-- The power back on the line, by maps to the object at each place; zero unless the lengths
agree. -/
def fromPower (π : ∀ a, M →ₗ[k] (f a).obj) :
    ∀ (n : ℕ) (L : List α), (⨂[k] _ : Fin n, M) →ₗ[k] (tensorList f L).obj
  | 0, [] => show (⨂[k] _ : Fin 0, M) →ₗ[k] k from
      PiTensorProduct.lift (MultilinearMap.constOfIsEmpty k _ 1)
  | n + 1, a :: L => show (⨂[k] _ : Fin (n + 1), M) →ₗ[k] (f a).obj ⊗[k] (tensorList f L).obj from
      TensorProduct.map (π a) (fromPower π n L) ∘ₗ unconsTensor n
  | 0, _ :: _ => 0
  | _ + 1, [] => 0

variable {P f}

omit [Fintype I] in
/-- A line in the power comes back as it was. -/
theorem fromPower_toPower {ι : ∀ a, (f a).obj →ₗ[k] M} {π : ∀ a, M →ₗ[k] (f a).obj}
    (h : ∀ a x, π a (ι a x) = x) : ∀ (n : ℕ) (L : List α), L.length = n → ∀ z,
      fromPower P f π n L (toPower P f ι n L z) = z
  | 0, [], _, z => by
    show PiTensorProduct.lift (MultilinearMap.constOfIsEmpty k _ (1 : k))
      ((show k from z) • PiTensorProduct.tprod k Fin.elim0) = (show k from z)
    exact (map_smul _ _ _).trans ((congrArg _ (PiTensorProduct.lift.tprod _)).trans (mul_one _))
  | n + 1, a :: L, hL, z => by
    revert z
    show ∀ z : (f a).obj ⊗[k] (tensorList f L).obj, TensorProduct.map (π a) (fromPower P f π n L)
      (unconsTensor n (consTensor n (TensorProduct.map (ι a) (toPower P f ι n L) z))) = z
    intro z
    rw [unconsTensor_consTensor]
    induction z with
    | zero => simp
    | tmul x y => simp [h, fromPower_toPower h n L (by simpa using hL)]
    | add x y hx hy => simp only [map_add, hx, hy]
  | 0, _ :: _, hL, _ => absurd hL (by simp)
  | n + 1, [], hL, _ => absurd hL (by simp)

omit [Fintype I] in
/-- An endomorphism at two places of the power after the line is the crossing before it, as soon
as this holds at every pair of objects. -/
theorem pairMap_comp_toPower_of_local [BraidedCategory P.FullSubcategory]
    {ι : ∀ a, (f a).obj →ₗ[k] M} {T : Module.End k (M ⊗[k] M)}
    (hT : ∀ a b, T ∘ₗ TensorProduct.map (ι a) (ι b) =
      TensorProduct.map (ι b) (ι a) ∘ₗ (β_ (f a) (f b)).hom.hom.hom.hom.hom) :
    ∀ (n : ℕ) (L : List α), L.length = n → ∀ (i j : Fin n) (hij : i ≠ j), (j : ℕ) = i + 1 →
      pairMap T hij ∘ₗ toPower P f ι n L =
          toPower P f ι n (swapAt L i) ∘ₗ (cross f L i true).hom.hom.hom.hom ∧
        pairMap T hij ∘ₗ toPower P f ι n (swapAt L i) ∘ₗ (cross f L i false).hom.hom.hom.hom =
          toPower P f ι n L
  | 0, _, _, i, _, _, _ => i.elim0
  | _ + 1, [], hL, _, _, _, _ => absurd hL (by simp)
  | 1, [_], _, i, j, _, hj => absurd hj (by have := i.isLt; have := j.isLt; omega)
  | n + 1 + 1, a :: L, hL, i, j, hij, hj => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · obtain rfl : j = Fin.succ 0 := Fin.ext (by simpa using hj)
      obtain ⟨b, L, rfl⟩ : ∃ b L', L = b :: L' :=
        List.exists_cons_of_length_eq_add_one (by simpa using hL)
      have hL' : L.length = n := by simpa using hL
      -- the two factors split off, at any endomorphism
      have key : ∀ (c d : α) (g : (f c).obj ⊗[k] (f d).obj →ₗ[k] (f d).obj ⊗[k] (f c).obj)
          (x : (f c).obj) (y : (f d).obj) (r : (tensorList f L).obj),
          toPower P f ι (n + 2) (d :: c :: L)
              (TensorProduct.assoc k _ _ _ (g (x ⊗ₜ y) ⊗ₜ[k] r)) =
            consTensor (n + 1) ((consTensor n).lTensor M (TensorProduct.assoc k M M _
              (TensorProduct.map (ι d) (ι c) (g (x ⊗ₜ y)) ⊗ₜ[k] toPower P f ι n L r))) := by
        intro c d g x y r
        let S : ((f d).obj ⊗[k] (f c).obj) ⊗[k] (tensorList f L).obj →ₗ[k]
            ⨂[k] _ : Fin (n + 1 + 1), M :=
          (show (f d).obj ⊗[k] ((f c).obj ⊗[k] (tensorList f L).obj) →ₗ[k]
              ⨂[k] _ : Fin (n + 1 + 1), M from toPower P f ι (n + 2) (d :: c :: L)) ∘ₗ
            (TensorProduct.assoc k _ _ _).toLinearMap
        show S (g (x ⊗ₜ y) ⊗ₜ[k] r) = _
        generalize g (x ⊗ₜ y) = z
        induction z with
        | zero => simp
        | tmul p q => rfl
        | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
      have hpure : ∀ (c d : α) (x : (f c).obj) (y : (f d).obj) (r : (tensorList f L).obj),
          pairMap T hij (toPower P f ι (n + 2) (c :: d :: L) (x ⊗ₜ[k] (y ⊗ₜ[k] r))) =
            toPower P f ι (n + 2) (d :: c :: L) (TensorProduct.assoc k _ _ _
              ((β_ (f c) (f d)).hom.hom.hom.hom.hom (x ⊗ₜ[k] y) ⊗ₜ[k] r)) := by
        intro c d x y r
        show pairMap T hij (consTensor (n + 1) (ι c x ⊗ₜ[k]
          consTensor n (ι d y ⊗ₜ[k] toPower P f ι n L r))) = _
        rw [pairMap_zero_one_consTensor, key c d _ x y r]
        exact congrArg (fun z => consTensor (n + 1) ((consTensor n).lTensor M
            (TensorProduct.assoc k M M _ (z ⊗ₜ[k] toPower P f ι n L r))))
          (LinearMap.congr_fun (hT c d) (x ⊗ₜ y))
      constructor
      · refine TensorProduct.ext_threefold' fun x y r => ?_
        exact hpure a b x y r
      · refine TensorProduct.ext_threefold' fun x y r => ?_
        show pairMap T hij (toPower P f ι (n + 2) (b :: a :: L)
          (TensorProduct.assoc k _ _ _ ((β_ (f b) (f a)).inv.hom.hom.hom.hom (x ⊗ₜ[k] y) ⊗ₜ[k] r))) = _
        have e : (β_ (f b) (f a)).hom.hom.hom.hom.hom ((β_ (f b) (f a)).inv.hom.hom.hom.hom (x ⊗ₜ[k] y)) =
            x ⊗ₜ[k] y :=
          congrArg (fun m : f a ⊗ f b ⟶ f a ⊗ f b => m.hom.hom.hom.hom (x ⊗ₜ[k] y))
            (β_ (f b) (f a)).inv_hom_id
        refine Eq.trans ?_ (congrArg (fun z => toPower P f ι (n + 2) (a :: b :: L)
          (TensorProduct.assoc k _ _ _ (z ⊗ₜ[k] r))) e)
        let S : ((f b).obj ⊗[k] (f a).obj) →ₗ[k] ⨂[k] _ : Fin (n + 1 + 1), M :=
          pairMap T hij ∘ₗ (show (f b).obj ⊗[k] ((f a).obj ⊗[k] (tensorList f L).obj) →ₗ[k]
              ⨂[k] _ : Fin (n + 1 + 1), M from toPower P f ι (n + 2) (b :: a :: L)) ∘ₗ
            (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ (TensorProduct.mk k _ _).flip r
        let S' : ((f b).obj ⊗[k] (f a).obj) →ₗ[k] ⨂[k] _ : Fin (n + 1 + 1), M :=
          (show (f a).obj ⊗[k] ((f b).obj ⊗[k] (tensorList f L).obj) →ₗ[k]
              ⨂[k] _ : Fin (n + 1 + 1), M from toPower P f ι (n + 2) (a :: b :: L)) ∘ₗ
            (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ (TensorProduct.mk k _ _).flip r ∘ₗ
              (show (f b).obj ⊗[k] (f a).obj →ₗ[k] (f a).obj ⊗[k] (f b).obj from
                (β_ (f b) (f a)).hom.hom.hom.hom.hom)
        exact LinearMap.congr_fun (show S = S' from TensorProduct.ext' fun p q => hpure b a p q r) _
    · obtain ⟨j', rfl⟩ : ∃ j', j = Fin.succ j' :=
        ⟨⟨i' + 1, by have := j.isLt; simp at hj; omega⟩, Fin.ext (by simpa using hj)⟩
      have hij' : i' ≠ j' := fun h => hij (h ▸ rfl)
      obtain ⟨h₁, h₂⟩ := pairMap_comp_toPower_of_local hT (n + 1) L (by simpa using hL) i' j' hij'
        (by simpa using hj)
      constructor
      · refine TensorProduct.ext' fun x r => ?_
        show pairMap T hij (consTensor (n + 1) (ι a x ⊗ₜ[k] toPower P f ι (n + 1) L r)) =
          consTensor (n + 1) (ι a x ⊗ₜ[k] toPower P f ι (n + 1) (swapAt L i')
            ((cross f L i' true).hom.hom.hom.hom r))
        rw [pairMap_succ_consTensor T hij' hij]
        exact congrArg (fun z => consTensor (n + 1) (ι a x ⊗ₜ[k] z)) (LinearMap.congr_fun h₁ r)
      · refine TensorProduct.ext' fun x r => ?_
        show pairMap T hij (consTensor (n + 1) (ι a x ⊗ₜ[k] toPower P f ι (n + 1) (swapAt L i')
            ((cross f L i' false).hom.hom.hom.hom r))) =
          consTensor (n + 1) (ι a x ⊗ₜ[k] toPower P f ι (n + 1) L r)
        rw [pairMap_succ_consTensor T hij' hij]
        exact congrArg (fun z => consTensor (n + 1) (ι a x ⊗ₜ[k] z)) (LinearMap.congr_fun h₂ r)

/-- **A crossing is the R-matrix at two places of the power**, for maps of modules into a module
with an R-matrix when the braiding is that of the R-matrix. -/
theorem pairMap_comp_toPower [BraidedCategory P.FullSubcategory]
    [Module (LusztigSpecialisation D ζ) M] [IsScalarTower k (LusztigSpecialisation D ζ) M]
    (ι : ∀ a, (f a).obj →ₗ[LusztigSpecialisation D ζ] M)
    {R : M ⊗[k] M →ₗ[k] M ⊗[k] M} (hR : IsRMatrixAction D ζ s word M M R)
    (hβ : ∀ a b, IsRMatrixCommutor D ζ s word (f a).obj (f b).obj
      (β_ (f a) (f b)).hom.hom.hom.hom.hom)
    (n : ℕ) (L : List α) (hL : L.length = n) (i j : Fin n) (hij : i ≠ j) (hj : (j : ℕ) = i + 1) :
    pairMap ((TensorProduct.comm k M M).toLinearMap ∘ₗ R) hij ∘ₗ
          toPower P f (fun a => (ι a).restrictScalars k) n L =
        toPower P f (fun a => (ι a).restrictScalars k) n (swapAt L i) ∘ₗ
          (cross f L i true).hom.hom.hom.hom ∧
      pairMap ((TensorProduct.comm k M M).toLinearMap ∘ₗ R) hij ∘ₗ
          toPower P f (fun a => (ι a).restrictScalars k) n (swapAt L i) ∘ₗ
            (cross f L i false).hom.hom.hom.hom =
        toPower P f (fun a => (ι a).restrictScalars k) n L := by
  refine pairMap_comp_toPower_of_local (fun a b => ?_) n L hL i j hij hj
  obtain ⟨Rab, hRab, hc⟩ := hβ a b
  rw [hc, LinearMap.comp_assoc, hRab.comp_map hR (ι a) (ι b), ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ Rab) (TensorProduct.ext' fun x y => rfl)

end Canon.LusztigSpecialisation

end
