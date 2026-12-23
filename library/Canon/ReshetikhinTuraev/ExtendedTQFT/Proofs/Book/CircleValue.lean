/-
The closed 2-cell of an open book in a category as a sum over coloured closures.
-/
import Canon.Lemmas.Braid.StrandReverse
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.CellAction
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Readings

/-!
# The value of an open book in a category

In the data of a premodular category the closed 2-cell of an open book is the sum over the
colourings of the closure of its framed pure braid.

## Main results

* `PlanarBook.tr_app_cell`: the trace of a framed pure braid at a pure tensor is the invariant of
  the coloured closure.
* `PlanarBook.closed_lift_cell`: the closed 2-cell.
-/

universe w v u

open CategoryTheory CategoryTheory.Semisimple TensorCat ReshetikhinTuraev
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.PlanarBook

open FinSemisimpleLinCat DeligneSymMonBicat BordismPresentation ModularObjectOfCategory

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  (K : V.BraidedCells A) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  {Δ : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
  (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)

section Retract

variable {J : Type*} {X : J → A} {W : A} {i : ∀ a, X a ⟶ W} {p : ∀ a, W ⟶ X a}
  (hip : ∀ a, i a ≫ p a = 𝟙 (X a))

include hip in
/-- The value of the product at a pure tensor is a retract of the power of an object. -/
theorem exists_retract : ∀ {n : ℕ} (a : Fin n → J),
    ∃ q : BraidRep.tensorPow W n ⟶
        (productHom K θ adjm adje tA t₂ t₁ n).functor.obj (powerPure V fun j => X (a j)),
      toPow K θ adjm adje tA t₂ t₁ X i a ≫ q = 𝟙 _ ∧ q ≫ toPow K θ adjm adje tA t₂ t₁ X i a =
        braidClosureValue.tensorPowMap n fun j => p (a j) ≫ i (a j)
  | 0, _ => ⟨K.ν.hom, K.ν.inv_hom_id, K.ν.hom_inv_id⟩
  | n + 1, a => by
    obtain ⟨q, h1, h2⟩ := exists_retract fun j => a j.succ
    let e := timesIso K (productHom K θ adjm adje tA t₂ t₁ n) (X (a 0))
      (powerPure V fun j => X (a j.succ))
    refine ⟨MonoidalCategory.tensorHom (p (a 0)) q ≫ e.inv, ?_, ?_⟩
    · have h {x y z : A} (e : x ≅ y) {f : y ⟶ z} {g : z ⟶ y} (hfg : f ≫ g = 𝟙 y) :
          (e.hom ≫ f) ≫ g ≫ e.inv = 𝟙 x := by
        rw [Category.assoc, reassoc_of% hfg, Iso.hom_inv_id]
      refine h e ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans ?_)
      rw [hip, h1, MonoidalCategory.id_tensorHom_id]
    · have h {x y z w : A} (e : x ≅ y) (f : y ⟶ z) (g : w ⟶ y) :
          (g ≫ e.inv) ≫ e.hom ≫ f = g ≫ f := by
        rw [Category.assoc, Iso.inv_hom_id_assoc]
      refine (h e _ _).trans ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans ?_)
      rw [h2]
      rfl

end Retract

variable [RightRigidCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] {θ} {J : Type*}
  {X : J → A} [Limits.HasBiproduct X] {c : J → k} {d : k}

/-- **The trace of a framed pure braid** at a pure tensor. -/
theorem tr_app_cell (hθ : IsTwist θ)
    (hc : ∀ a, θ.hom.app (X a) = c a • 𝟙 (X a)) (h0 : ∀ a, c a ≠ 0)
    (h1 : 𝟙 (MonoidalCategory.tensorUnit A.carrier) ≠ 0)
    (htA : ∀ (x : A) (f : x ⟶ x),
      ribbonTrace θ f = (d * tA.tr x f) • 𝟙 (MonoidalCategory.tensorUnit A.carrier)) {n : ℕ}
    (b : Monodromy n) (col : Component b.closure → J) :
    let F := productHom K θ adjm adje tA t₂ t₁ (n + 1)
    let f : F ≅ F := b.cell (data K θ adjm adje tA t₂ t₁)
    let P := powerPure V fun j => X (col (Component.mk b.closure j))
    d * tA.tr (F.functor.obj P) (NatTrans.app f.hom P) =
      (∏ j, c (col (Component.mk b.closure j)) ^ b.framing j) *
        endScalar k (braidClosureValue.colouredTrace θ X b.closure col) := by
  intro F f P
  obtain ⟨q, hq, hq'⟩ := exists_retract K θ adjm adje tA t₂ t₁ (i := Limits.biproduct.ι X)
    (Limits.biproduct.ι_π_self X) fun j => col (Component.mk b.closure j)
  have h := app_cell K θ adjm adje tA t₂ t₁ (Limits.biproduct.ι X) hc hθ h0 b
    fun j => col (Component.mk b.closure j)
  let T := toPow K θ adjm adje tA t₂ t₁ X (Limits.biproduct.ι X)
    fun j => col (Component.mk b.closure j)
  have hf : NatTrans.app f.hom P = (∏ j, c (col (Component.mk b.closure j)) ^ b.framing j) •
      ((T ≫ (b.operator (⨁ X)).hom) ≫ q) :=
    calc NatTrans.app f.hom P = NatTrans.app f.hom P ≫ T ≫ q :=
          (Category.comp_id _).symm.trans (congrArg _ hq.symm)
      _ = (NatTrans.app f.hom P ≫ T) ≫ q := (Category.assoc _ _ _).symm
      _ = _ := (congrArg (· ≫ q) h).trans (Linear.smul_comp _ _ _ _ _ _)
  have ht : braidClosureValue.colouredTrace θ X b.closure col =
      (d * tA.tr _ (q ≫ T ≫ (b.operator (⨁ X)).hom)) •
        𝟙 (MonoidalCategory.tensorUnit A.carrier) := by
    refine Eq.trans ?_ (htA _ _)
    rw [← Category.assoc, hq']
    rfl
  rw [hf, map_smul, ht, endScalar_smul_id k h1, tA.comm, smul_eq_mul, mul_left_comm]

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- **The closed 2-cell of an open book in the category on a circle** is the sum over the colourings
of the closure, with one factor for each component and one more. -/
theorem closed_lift_cell [IsAlgClosed k] [Fintype (TensorCat.SimpleClass A.carrier)]
    [Limits.HasBiproduct fun a : TensorCat.SimpleClass A.carrier => a.out]
    (hC : IsPremodular k θ) (hd : d ≠ 0)
    (htA : ∀ (x : A) (f : x ⟶ x),
      ribbonTrace θ f = (d * tA.tr x f) • 𝟙 (MonoidalCategory.tensorUnit A.carrier))
    (ht₂ : ∀ {x y : A} (f : x ⟶ x) (g : y ⟶ y),
      t₂.tr (V.box.pure x y) (V.box.pureHom f g) = tA.tr x f * tA.tr y g)
    (ht₁ : ∀ a : k, t₁.tr V.unitObj (a • 𝟙 V.unitObj) = a) {n : ℕ} (b : Monodromy n) :
    let D := data K θ adjm adje tA t₂ t₁
    (closed D (lift D (b.cell D)).hom :
        𝟙 V.monoidal.tensorUnit.unit ⟶ 𝟙 V.monoidal.tensorUnit.unit) =
      (d ^ (-(Fintype.card (Component b.closure) : ℤ) - 1) *
        b.kirbySum k θ fun a : TensorCat.SimpleClass A.carrier => a.out) •
        𝟙 (𝟙 V.monoidal.tensorUnit.unit) := by
  intro D
  have := hC.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := A.carrier)
  have := IsFusion.simple_unit k A.carrier
  refine (closed_lift_data tA ht₁ K adjm adje t₂ hd hC.2 htA ht₂ (b.cell D)).trans ?_
  refine congrArg (· • 𝟙 (𝟙 V.monoidal.tensorUnit.unit)) ?_
  have hw : Braid.strandPerm b.closure = 1 := by
    rw [Braid.strandPerm_reverse, b.strandPerm_word, inv_one]
  have hone {i j : Fin (n + 1)} (h : (Braid.strandPerm b.closure).SameCycle i j) : i = j := by
    obtain ⟨m, hm⟩ := h
    rwa [hw, one_zpow, Equiv.Perm.one_apply] at hm
  let E : Fin (n + 1) ≃ Component b.closure := Equiv.ofBijective (Component.mk b.closure)
    ⟨fun i j h => hone (Quotient.exact h), Quotient.mk_surjective⟩
  have hE (j) : b.frame (E j) = b.framing j := congrArg b.framing (hone (Quotient.exact
    (Quotient.out_eq (s := Equiv.Perm.SameCycle.setoid (Braid.strandPerm b.closure)) (E j))))
  have hcard : Fintype.card (Component b.closure) = n + 1 := by
    rw [← Fintype.card_congr E, Fintype.card_fin]
  have h1 : 𝟙 (MonoidalCategory.tensorUnit A.carrier) ≠ 0 := id_nonzero _
  have hdim (a : TensorCat.SimpleClass A.carrier) :
      ribbonScalarDim k θ a.out = d * tA.tr a.out (𝟙 a.out) := by
    rw [ribbonScalarDim, ribbonDim, htA, endScalar_smul_id k h1]
  rw [hcard, Monodromy.kirbySum, Finset.mul_sum,
    ← Equiv.sum_comp (E.symm.arrowCongr (Equiv.refl (TensorCat.SimpleClass A.carrier)))]
  refine Finset.sum_congr rfl fun col _ => ?_
  have hs (a : TensorCat.SimpleClass A.carrier) :
      θ.hom.app a.out = twistScalar k θ a.out • 𝟙 a.out :=
    (twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)).symm
  have ht := tr_app_cell K adjm adje tA t₂ t₁
    (X := fun a : TensorCat.SimpleClass A.carrier => a.out) hC.2.1 hs (twistScalar_out_ne_zero k θ)
    h1 htA b col
  have hp : ∏ c, ribbonScalarDim k θ (col c).out * twistScalar k θ (col c).out ^ b.frame c =
      d ^ (n + 1) * (∏ j, tA.tr (col (E j)).out (𝟙 _)) *
        ∏ j, twistScalar k θ (col (E j)).out ^ b.framing j := by
    rw [← Equiv.prod_comp E, Finset.prod_mul_distrib]
    simp only [hdim, hE, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hp]
  have hd' : d ^ (-((n + 1 : ℕ) : ℤ) - 1) * d ^ (n + 1) * d = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hd, ← zpow_add_one₀ hd]
    simp
  have h {L T s e u v : k} (h : d * T = s * e) (huv : u * v * d = 1) :
      L * T = u * (v * L * s * e) := by
    rw [mul_assoc _ s e, ← h, ← one_mul (L * T), ← huv]
    ring
  exact h ht hd'

end FurtherProofs.PlanarBook

end
