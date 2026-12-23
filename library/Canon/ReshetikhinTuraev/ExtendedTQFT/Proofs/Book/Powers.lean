/-
The closed 2-cell of an open book in a category as a sum over simple objects.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.TraceLift
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Traced
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Weights

/-!
# Open books in the data of a category

The data of a modular object on a category `A` give to the product of `n` factors the traces of
`A` on both sides.  So the closed 2-cell of an open book is a sum over the pure tensors of simple
objects.

## Main definitions

* `PlanarBook.powerCat V A n`: the power `A ⊠ (A ⊠ (⋯ ⊠ 1))`.
* `PlanarBook.powerPure V x`: the pure tensor of `n` objects.
* `PlanarBook.powerTrace V tA t₁ n`: the trace on the power.

## Main results

* `PlanarBook.isTraced_product`: the product of the data is traced.
* `PlanarBook.closed_lift_data`: the closed 2-cell as a sum.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Semisimple
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.PlanarBook

open FinSemisimpleLinCat DeligneSymMonBicat BordismPresentation ModularObjectOfCategory

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)
  {A : FinSemisimpleLinCat.{w, v, u} k}

variable (A) in
/-- The powers `A ⊠ (A ⊠ (⋯ ⊠ 1))` of a category. -/
def powerCat (n : ℕ) : FinSemisimpleLinCat.{w, v, u} k :=
  V.toSymMonBicat.evalWord (fun _ => A) (powerWord n)

/-- The pure tensor of `n` objects. -/
def powerPure : ∀ {n : ℕ} (_ : Fin n → A), powerCat V A n
  | 0, _ => V.unitObj
  | _ + 1, x => V.box.pure (x 0) (powerPure fun j => x j.succ)

section Simple

variable {I : Type*} {X : I → A}

/-- The pure tensors of a Hom-orthogonal family form a Hom-orthogonal family. -/
theorem homOrthogonal_powerPure (o : HomOrthogonal X) :
    ∀ n, HomOrthogonal fun a : Fin n → I => powerPure V fun j => X (a j)
  | 0 => fun a b h => absurd (Subsingleton.elim a b) h
  | n + 1 => fun a b h => LinearTrace.homOrthogonal_pure V.box o (homOrthogonal_powerPure o n)
      (i := (a 0, Fin.tail a)) (j := (b 0, Fin.tail b)) fun e => h (by
        rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, (Prod.mk.inj e).1, (Prod.mk.inj e).2])

/-- A pure tensor of objects with scalar endomorphisms has scalar endomorphisms. -/
theorem exists_eq_smul_id_powerPure :
    ∀ {n : ℕ} {x : Fin n → A} (_ : ∀ j (f : x j ⟶ x j), ∃ c : k, f = c • 𝟙 (x j))
      (f : powerPure V x ⟶ powerPure V x), ∃ c : k, f = c • 𝟙 (powerPure V x)
  | 0, _, _, f => V.exists_eq_smul f
  | _ + 1, _, h, f => LinearTrace.exists_eq_smul_id_pure V.box (h 0)
      (exists_eq_smul_id_powerPure fun j => h j.succ) f

/-- The pure tensors of a generating family generate the power. -/
theorem generatesSummands_powerPure (h : GeneratesSummands X) :
    ∀ n, GeneratesSummands fun a : Fin n → I => powerPure V fun j => X (a j)
  | 0 => fun Z => by
    obtain ⟨n, _, p, s, hps⟩ := V.generates_unitObj Z
    exact ⟨n, fun _ => Fin.elim0, p, s, hps⟩
  | n + 1 => fun Z => by
    obtain ⟨m, j, p, s, hps⟩ := V.box.generates_pure_of h (generatesSummands_powerPure h n) Z
    exact ⟨m, fun l => Fin.cons (j l).1 (j l).2, p, s, hps⟩

end Simple

variable (tA : LinearTrace k A) (t₁ : LinearTrace k V.monoidal.tensorUnit.unit)

/-- The trace on the powers of a category with a trace. -/
def powerTrace : ∀ n, LinearTrace k (powerCat V A n)
  | 0 => t₁
  | n + 1 => (LinearTrace.exists_product V.box tA (powerTrace n)).choose

/-- The trace of a pure tensor is the product of the traces. -/
theorem powerTrace_pure {n : ℕ} {x : A} {y : powerCat V A n} (f : x ⟶ x) (g : y ⟶ y) :
    (powerTrace V tA t₁ (n + 1)).tr (V.box.pure x y) (V.box.pureHom f g) =
      tA.tr x f * (powerTrace V tA t₁ n).tr y g :=
  (LinearTrace.exists_product V.box tA (powerTrace V tA t₁ n)).choose_spec f g

variable {t₁} (ht₁ : ∀ a : k, t₁.tr V.unitObj (a • 𝟙 V.unitObj) = a)

include ht₁ in
/-- The weight of a pure tensor is the product of the weights. -/
theorem powerTrace_id : ∀ {n : ℕ} (x : Fin n → A),
    (powerTrace V tA t₁ n).tr (powerPure V x) (𝟙 _) = ∏ j, tA.tr (x j) (𝟙 (x j))
  | 0, _ => (congrArg (t₁.tr V.unitObj) (one_smul k (𝟙 V.unitObj)).symm).trans (ht₁ 1)
  | n + 1, x => by
    rw [Fin.prod_univ_succ, ← powerTrace_id fun j => x j.succ, ← powerTrace_pure]
    exact congrArg ((powerTrace V tA t₁ (n + 1)).tr _) (V.box.pureHom_id _ _).symm

variable {V}

/-- A functor with a right adjoint is traced for the transpose of the counit. -/
theorem isTraced_of_adjunction {X Y : FinSemisimpleLinCat.{w, v, u} k} {F : X ⟶ Y} {R : Y ⟶ X}
    (adj : F.functor ⊣ R.functor) (t : LinearTrace k X) (t' : LinearTrace k Y) :
    IsTraced F R (ofNatTrans (F := R ≫ F) (G := 𝟙 Y) adj.counit)
      (ofNatTrans (F := 𝟙 Y) (G := R ≫ F) (LinearTrace.counitDagger t t' adj)) t t' :=
  ⟨⟨bicategoryAdjunction adj, rfl⟩, fun y E =>
    (congrArg (fun f => t'.tr y ((LinearTrace.counitDagger t t' adj).app y ≫ F.functor.map E ≫ f))
      (Category.comp_id _).symm).trans ((LinearTrace.tr_counitDagger_comp t t' adj E (𝟙 y)).trans
        (congrArg (t.tr _) (by rw [CategoryTheory.Functor.map_id, Category.comp_id])))⟩

variable [MonoidalCategory A] [BraidedCategory A] (K : V.BraidedCells A)
  (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) {Δ : A ⟶ V.monoidal.tensorObj A A}
  {cap : A ⟶ V.monoidal.tensorUnit.unit} (adjm : K.m.functor ⊣ Δ.functor)
  (adje : K.e.functor ⊣ cap.functor) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)

/-- **The product of the data is traced.** -/
theorem isTraced_product
    (ht₂ : ∀ {x y : A} (f : x ⟶ x) (g : y ⟶ y),
      t₂.tr (V.box.pure x y) (V.box.pureHom f g) = tA.tr x f * tA.tr y g) :
    ∀ n, IsTraced (X := powerCat V A n) (Y := A) (product (data K θ adjm adje tA t₂ t₁) n)
      (coproduct (data K θ adjm adje tA t₂ t₁) n) (join (data K θ adjm adje tA t₂ t₁) n)
      (split (data K θ adjm adje tA t₂ t₁) n) (powerTrace V tA t₁ n) tA
  | 0 => isTraced_of_adjunction adje t₁ tA
  | n + 1 => ((isTraced_product ht₂ n).tensor tA (powerTrace_pure V tA t₁) ht₂).comp
      (isTraced_of_adjunction adjm t₂ tA)

include ht₁

omit [MonoidalCategory A] [BraidedCategory A] in
/-- A 2-cell on the identity of the unit category is the scalar by which it acts on the
generator. -/
theorem eq_smul_id_of_tr (c : 𝟙 V.monoidal.tensorUnit.unit ⟶ 𝟙 V.monoidal.tensorUnit.unit) :
    c = t₁.tr V.unitObj (NatTrans.app c V.unitObj) • 𝟙 (𝟙 V.monoidal.tensorUnit.unit) := by
  refine V.generates_unitObj.natTrans_ext (F := 𝟭 _) (F' := 𝟭 _) fun _ => ?_
  obtain ⟨a, ha⟩ := V.exists_eq_smul (NatTrans.app c V.unitObj)
  change NatTrans.app c V.unitObj = t₁.tr V.unitObj (NatTrans.app c V.unitObj) • 𝟙 V.unitObj
  rw [ha, ht₁]

/-- A 2-cell on the identity, closed between the unit and the counit, is its trace at the unit
object. -/
theorem close_data (c : 𝟙 A ⟶ 𝟙 A) :
    (close (data K θ adjm adje tA t₂ t₁) c :
      𝟙 V.monoidal.tensorUnit.unit ⟶ 𝟙 V.monoidal.tensorUnit.unit) =
      tA.tr (K.e.functor.obj V.unitObj) (NatTrans.app c (K.e.functor.obj V.unitObj)) •
        𝟙 (𝟙 V.monoidal.tensorUnit.unit) := by
  refine (eq_smul_id_of_tr ht₁ _).trans ?_
  let z : 𝟙 V.monoidal.tensorUnit.unit ⟶ 𝟙 V.monoidal.tensorUnit.unit :=
    close (data K θ adjm adje tA t₂ t₁) c
  have h : NatTrans.app z V.unitObj =
      (adje.unit.app V.unitObj ≫ cap.functor.map (NatTrans.app c (K.e.functor.obj V.unitObj))) ≫
        LinearTrace.unitDaggerApp t₁ tA adje V.unitObj := by
    change NatTrans.app (ofNatTrans (F := 𝟙 V.monoidal.tensorUnit.unit) (G := K.e ≫ cap) adje.unit
      ⊗≫ K.e ◁ c ▷ cap ⊗≫ ofNatTrans (F := K.e ≫ cap) (G := 𝟙 V.monoidal.tensorUnit.unit)
        (LinearTrace.unitDagger t₁ tA adje)) V.unitObj = _
    simp only [bicategoricalComp, app_comp, app_whiskerLeft, app_whiskerRight]
    simp [app_leftUnitor_hom, app_leftUnitor_inv, app_whiskerLeft]
    rfl
  congr 1
  refine (congrArg (t₁.tr V.unitObj) h).trans ?_
  refine (LinearTrace.tr_comp_unitDaggerApp t₁ tA adje _).trans ?_
  congr 1
  simp

variable [IsAlgClosed k] [RightRigidCategory A] [TensorCat.IsFusion k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] {θ}

/-- **The closed 2-cell of an open book as a sum over the simple objects.**  The sum runs over the
pure tensors of simple objects, with the products of their weights. -/
theorem closed_lift_data {d : k} (hd : d ≠ 0) (hθ : TensorCat.IsRibbon θ)
    (htA : ∀ (x : A) (f : x ⟶ x), TensorCat.ribbonTrace θ f =
      (d * tA.tr x f) • 𝟙 (MonoidalCategoryStruct.tensorUnit A.carrier))
    (ht₂ : ∀ {x y : A} (f : x ⟶ x) (g : y ⟶ y),
      t₂.tr (V.box.pure x y) (V.box.pureHom f g) = tA.tr x f * tA.tr y g) {n : ℕ}
    (b : product (data K θ adjm adje tA t₂ t₁) n ≅ product (data K θ adjm adje tA t₂ t₁) n) :
    let F : powerCat V A n ⟶ A := product (data K θ adjm adje tA t₂ t₁) n
    let b' : F ⟶ F := b.hom
    (closed (data K θ adjm adje tA t₂ t₁) (lift (data K θ adjm adje tA t₂ t₁) b).hom :
        𝟙 V.monoidal.tensorUnit.unit ⟶ 𝟙 V.monoidal.tensorUnit.unit) =
      (∑ a : Fin n → TensorCat.SimpleClass A.carrier,
        (∏ j, tA.tr (a j).out (𝟙 (a j).out)) *
          tA.tr (F.functor.obj (powerPure V fun j => (a j).out))
            (NatTrans.app b' (powerPure V fun j => (a j).out))) •
        𝟙 (𝟙 V.monoidal.tensorUnit.unit) := by
  intro F b'
  have := TensorCat.IsLocallyFinite.hasKernels k A.carrier
  have hs (i : TensorCat.SimpleClass A.carrier) (f : i.out ⟶ i.out) : ∃ c : k, f = c • 𝟙 i.out :=
    TensorCat.IsLocallyFinite.exists_eq_smul_id_of_simple k i.out inferInstance f
  have hdec := fun x : A => TensorCat.nonempty_decomposition_out k (C := A.carrier) x
  have hw (i : TensorCat.SimpleClass A.carrier) : tA.tr i.out (𝟙 i.out) ≠ 0 :=
    tr_id_ne_zero tA (hs i) (TensorCat.SimpleClass.id_out_ne_zero i)
  let P : (Fin n → TensorCat.SimpleClass A.carrier) → powerCat V A n :=
    fun a => powerPure V fun j => (a j).out
  have hP (a) : (powerTrace V tA t₁ n).tr (P a) (𝟙 (P a)) = ∏ j, tA.tr (a j).out (𝟙 (a j).out) :=
    powerTrace_id V tA ht₁ fun j => (a j).out
  have ho : HomOrthogonal P := homOrthogonal_powerPure V TensorCat.SimpleClass.homOrthogonal_out n
  have hsP (a) (f : P a ⟶ P a) : ∃ c : k, f = c • 𝟙 (P a) :=
    exists_eq_smul_id_powerPure V (fun j => hs (a j)) f
  have h0 (a) (h : 𝟙 (P a) = 0) : False :=
    Finset.prod_ne_zero_iff.2 (fun j _ => hw (a j)) ((hP a).symm.trans (by rw [h, map_zero]))
  have hdP (Z : powerCat V A n) : Nonempty (Decomposition P Z) := by
    obtain ⟨m, j, p, s, hps⟩ := generatesSummands_powerPure V (X := fun i =>
      (i : TensorCat.SimpleClass A.carrier).out) (fun x => by
        obtain ⟨D⟩ := hdec x
        exact ⟨D.n, D.idx, D.π, D.ι, D.total⟩) n Z
    exact Decomposition.nonempty_of_sum_comp_eq_id ho hsP j p s hps
  rw [closed, traceCell_lift]
  refine (close_data tA ht₁ K θ adjm adje t₂ _).trans (congrArg (· • _) ?_)
  refine (tr_bubbleCell_unit K adjm tA t₂ hd hθ htA ht₂ _ K.ν).trans ?_
  have hc (y : A) := (isTraced_product (t₁ := t₁) tA K θ adjm adje t₂ ht₂ n).tr_app_eq_sum ho hsP
    h0 hdP b' y
  have hb (a) := (hdec (F.functor.obj (P a))).some.trace_eq_sum_trace_rightComp
    TensorCat.SimpleClass.homOrthogonal_out hs TensorCat.SimpleClass.id_out_ne_zero tA.tr
    (fun _ _ => tA.comm) (NatTrans.app b' (P a))
  refine (Finset.sum_congr rfl fun j _ => congrArg _ (hc j.out)).trans ?_
  simp only [Finset.mul_sum, hP]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (congrArg _ (hb a).symm)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trace_leftComp tA, mul_left_comm]

end FurtherProofs.PlanarBook

end
