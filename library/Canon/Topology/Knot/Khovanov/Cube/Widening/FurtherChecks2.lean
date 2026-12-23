import Canon.Topology.Knot.Khovanov.Cube


universe u v

namespace Khovanov

namespace TotalOrdering

variable {I : Type v} [DecidableEq I] {L : Finset I}

theorem length_eq (x : TotalOrdering L) : x.1.length = L.card := by
  rw [← List.toFinset_card_of_nodup x.2.1, x.2.2]

def enum (x : TotalOrdering L) : Fin L.card ≃ {a // a ∈ L} :=
  (finCongr x.length_eq.symm).trans ((List.Nodup.getEquiv x.1 x.2.1).trans
    (Equiv.subtypeEquivRight fun a => by rw [← List.mem_toFinset, x.2.2]))

theorem enum_apply (x : TotalOrdering L) (i : Fin L.card) :
    (x.enum i).1 = x.1[i.1]'(by rw [x.length_eq]; exact i.2) :=
  rfl

def ofEnum (e : Fin L.card ≃ {a // a ∈ L}) : TotalOrdering L :=
  ⟨List.ofFn fun i => (e i).1, List.nodup_ofFn.2 (Subtype.val_injective.comp e.injective), by
    ext a
    rw [List.mem_toFinset, List.mem_ofFn']
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro h
      exact ⟨e.symm ⟨a, h⟩, by simp⟩⟩

theorem ofEnum_enum (x : TotalOrdering L) : ofEnum x.enum = x := by
  refine Subtype.ext (List.ext_getElem (by simp [ofEnum, x.length_eq]) fun t h₁ h₂ => ?_)
  simp only [ofEnum, List.getElem_ofFn, enum_apply]

theorem enum_ofEnum (e : Fin L.card ≃ {a // a ∈ L}) : (ofEnum e).enum = e := by
  refine Equiv.ext fun i => Subtype.ext ?_
  simp only [enum_apply, ofEnum, List.getElem_ofFn]

def permTo (x y : TotalOrdering L) : Equiv.Perm (Fin L.card) :=
  y.enum.trans x.enum.symm

def parity (x y : TotalOrdering L) : ℕ :=
  if Equiv.Perm.sign (permTo x y) = 1 then 0 else 1

theorem ofEnum_permTo_trans (x y : TotalOrdering L) :
    ofEnum ((permTo x y).trans x.enum) = y := by
  have h : (permTo x y).trans x.enum = y.enum := Equiv.ext fun i => by simp [permTo]
  rw [h, ofEnum_enum]

theorem permTo_ofEnum (x : TotalOrdering L) (σ : Equiv.Perm (Fin L.card)) :
    permTo x (ofEnum (σ.trans x.enum)) = σ := by
  rw [permTo, enum_ofEnum]
  exact Equiv.ext fun i => by simp

theorem permTo_symm (x y : TotalOrdering L) : permTo y x = (permTo x y)⁻¹ :=
  Equiv.ext fun _ => rfl

theorem neg_one_pow_parity (k : Type u) [CommRing k] (x y : TotalOrdering L) :
    (-1 : k) ^ parity x y = ((Equiv.Perm.sign (permTo x y) : ℤ) : k) := by
  unfold parity
  rcases Int.units_eq_one_or (Equiv.Perm.sign (permTo x y)) with h | h
  · simp [h]
  · simp [h, show (-1 : ℤˣ) ≠ 1 by decide]

end TotalOrdering

theorem ofFn_comp_swap {α : Type*} {n : ℕ} (f : Fin n → α) (i j : Fin n) (hij : j.1 = i.1 + 1) :
    List.ofFn (f ∘ Equiv.swap i j) =
      (List.ofFn f).take i.1 ++ f j :: f i :: (List.ofFn f).drop (i.1 + 2) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only at hij
  subst hij
  have hlen : ((List.ofFn f).take i).length = i := by simp; omega
  refine List.ext_getElem (by simp; omega) fun t h₁ h₂ => ?_
  simp only [List.getElem_ofFn, Function.comp_apply]
  rcases lt_trichotomy t i with h | rfl | h
  · rw [List.getElem_append_left (by rw [hlen]; exact h),
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
    simp
  · rw [List.getElem_append_right (by rw [hlen])]
    simp [hlen]
  · rcases (show t = i + 1 ∨ i + 1 < t by omega) with rfl | h'
    · rw [List.getElem_append_right (by rw [hlen]; omega)]
      simp [hlen]
    · rw [List.getElem_append_right (by rw [hlen]; omega),
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
      have ht : t - ((List.ofFn f).take i).length = t - i - 2 + 1 + 1 := by rw [hlen]; omega
      simp only [ht, List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
      congr 2
      omega

theorem ofFn_eq_take_append {α : Type*} {n : ℕ} (f : Fin n → α) (i j : Fin n)
    (hij : j.1 = i.1 + 1) :
    List.ofFn f = (List.ofFn f).take i.1 ++ f i :: f j :: (List.ofFn f).drop (i.1 + 2) := by
  conv_lhs => rw [← List.take_append_drop i.1 (List.ofFn f)]
  rw [List.drop_eq_getElem_cons (by simp), List.drop_eq_getElem_cons (by simp; omega)]
  have hi : (List.ofFn f)[i.1]'(by simp) = f i := by simp
  have hj : (List.ofFn f)[i.1 + 1]'(by simp; omega) = f j := by
    rw [List.getElem_ofFn]
    exact congrArg f (Fin.ext hij.symm)
  rw [hi, hj]

theorem single_ofEnum_swap_add_mem (k : Type u) [CommRing k] {I : Type v} [DecidableEq I]
    {L : Finset I} (e : Fin L.card ≃ {a // a ∈ L}) (i j : Fin L.card) (hij : j.1 = i.1 + 1) :
    Finsupp.single (TotalOrdering.ofEnum ((Equiv.swap i j).trans e)) (1 : k) +
      Finsupp.single (TotalOrdering.ofEnum e) 1 ∈ Submodule.span k (orientationRel k L) := by
  rw [add_comm]
  exact Submodule.subset_span ⟨TotalOrdering.ofEnum e,
    TotalOrdering.ofEnum ((Equiv.swap i j).trans e), (List.ofFn fun t => (e t).1).take i.1,
        (List.ofFn fun t => (e t).1).drop (i.1 + 2),
    (e i).1, (e j).1, ofFn_eq_take_append (fun t => (e t).1) i j hij,
    ofFn_comp_swap (fun t => (e t).1) i j hij, rfl⟩

theorem perm_induction_neighbour {n : ℕ} {motive : Equiv.Perm (Fin n) → Prop} (one : motive 1)
    (mul : ∀ σ τ, motive σ → motive τ → motive (σ * τ))
    (swap : ∀ i j : Fin n, j.1 = i.1 + 1 → motive (Equiv.swap i j)) (σ : Equiv.Perm (Fin n)) :
    motive σ := by
  cases n with
  | zero => rw [Subsingleton.elim σ 1]; exact one
  | succ m =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hσ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact swap _ _ (by simp)
    | one => exact one
    | mul x y _ _ hx hy => exact mul x y hx hy

theorem mk_single_ofEnum_trans (k : Type u) [CommRing k] {I : Type v} [DecidableEq I]
    {L : Finset I} (σ : Equiv.Perm (Fin L.card)) (e : Fin L.card ≃ {a // a ∈ L}) :
    (Submodule.Quotient.mk (Finsupp.single (TotalOrdering.ofEnum (σ.trans e)) (1 : k)) :
      OrientationModule k L) = ((Equiv.Perm.sign σ : ℤ) : k) •
        Submodule.Quotient.mk (Finsupp.single (TotalOrdering.ofEnum e) 1) := by
  revert e
  refine perm_induction_neighbour (motive := fun σ => ∀ e : Fin L.card ≃ {a // a ∈ L},
    (Submodule.Quotient.mk (Finsupp.single (TotalOrdering.ofEnum (σ.trans e)) (1 : k)) :
      OrientationModule k L) = ((Equiv.Perm.sign σ : ℤ) : k) •
        Submodule.Quotient.mk (Finsupp.single (TotalOrdering.ofEnum e) 1)) ?_ ?_ ?_ σ
  · intro e
    rw [show (1 : Equiv.Perm (Fin L.card)).trans e = e from Equiv.refl_trans e]
    simp
  · intro σ τ hσ hτ e
    rw [show (σ * τ).trans e = τ.trans (σ.trans e) from Equiv.ext fun _ => rfl, hτ, hσ,
      smul_smul, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_comm]
  · intro i j hij e
    have hmem := single_ofEnum_swap_add_mem k e i j hij
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_add] at hmem
    rw [Equiv.Perm.sign_swap (fun h => by rw [h] at hij; omega), eq_neg_of_add_eq_zero_left hmem]
    simp

theorem span_orientationRel_eq_span_sign (k : Type u) [CommRing k] {I : Type v} [DecidableEq I]
    (L : Finset I) :
    Submodule.span k (orientationRel k L) = Submodule.span k {v | ∃ x y : TotalOrdering L,
      v = Finsupp.single x 1 - (-1 : k) ^ TotalOrdering.parity x y • Finsupp.single y 1} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, y, l₁, l₂, u, w, hx, hy, rfl⟩
    have hlen : l₁.length + 2 + l₂.length = L.card := by
      rw [← x.length_eq, hx]; simp; omega
    let i : Fin L.card := ⟨l₁.length, by omega⟩
    let j : Fin L.card := ⟨l₁.length + 1, by omega⟩
    have hf : List.ofFn (fun t => (x.enum t).1) = l₁ ++ u :: w :: l₂ :=
      (congrArg Subtype.val (TotalOrdering.ofEnum_enum x)).trans hx
    have hy' : y = TotalOrdering.ofEnum ((Equiv.swap i j).trans x.enum) := by
      refine Subtype.ext ?_
      rw [hy]
      show _ = List.ofFn ((fun t => (x.enum t).1) ∘ Equiv.swap i j)
      rw [ofFn_comp_swap _ i j rfl, hf]
      have hu : (x.enum i).1 = u := by rw [TotalOrdering.enum_apply]; simp [hx, i]
      have hw : (x.enum j).1 = w := by rw [TotalOrdering.enum_apply]; simp [hx, j]
      simp [hu, hw, i]
    have hp : TotalOrdering.parity x y = 1 := by
      rw [TotalOrdering.parity, hy', TotalOrdering.permTo_ofEnum,
        Equiv.Perm.sign_swap (by simp [i, j, Fin.ext_iff])]
      decide
    exact Submodule.subset_span ⟨x, y, by rw [hp]; simp [sub_eq_add_neg]⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    refine (Submodule.Quotient.eq _).1 ?_
    rw [Submodule.Quotient.mk_smul, TotalOrdering.neg_one_pow_parity]
    have h := mk_single_ofEnum_trans k (TotalOrdering.permTo y x) y.enum
    rw [TotalOrdering.ofEnum_permTo_trans, TotalOrdering.ofEnum_enum, TotalOrdering.permTo_symm,
      Equiv.Perm.sign_inv] at h
    exact h

theorem orientationModule_mk_eq_sign_smul (k : Type u) [CommRing k] {I : Type v} [DecidableEq I]
    {L : Finset I} (x y : TotalOrdering L) :
    (Submodule.Quotient.mk (Finsupp.single y (1 : k)) : OrientationModule k L) =
      (-1 : k) ^ TotalOrdering.parity x y • Submodule.Quotient.mk (Finsupp.single x 1) := by
  rw [TotalOrdering.neg_one_pow_parity]
  have h := mk_single_ofEnum_trans k (TotalOrdering.permTo x y) x.enum
  rwa [TotalOrdering.ofEnum_permTo_trans, TotalOrdering.ofEnum_enum] at h

end Khovanov
