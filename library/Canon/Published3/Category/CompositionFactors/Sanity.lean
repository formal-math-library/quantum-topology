import Canon.Published3.Category.CompositionFactors
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Canon.Lemmas.Links3.Category.FlagModule
import Canon.Lemmas.Links3.Category.JordanHolderSnoc
import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Tests for sequences of composition factors

* The empty sequence belongs to the zero objects, the sequence of one simple object `S` to the
  objects isomorphic to `S`, and a longer sequence splits into the class of a simple quotient
  `X / Y` and a sequence of `Y`.
* Two sequences of one object are permutations of each other, and the number of times that a simple
  object `S` occurs is the multiplicity `[X : S]` of `CategoryTheory.compositionMultiplicity`.
* The plane, as a module over its endomorphisms that preserve an axis, has its two factors in one
  order only: the quotient by the axis comes first.
-/

namespace Published3.HasCompositionFactors

open CategoryTheory CategoryTheory.Limits TensorCat
open JordanHolder

universe v u

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

/-- Property. The empty list belongs to the zero objects only. -/
theorem nil_iff : HasCompositionFactors X [] ↔ IsZero X := by
  rw [← exists_jordanHolderSeries_length_eq_zero_iff]
  refine exists_congr fun s => ?_
  rw [eq_comm, List.ofFn_eq_nil_iff]

/-- Property. The sequences of composition factors are determined step by step from the top: the
first entry is the class of a simple quotient `X / Y`, the others are a sequence of composition
factors of `Y`. -/
theorem cons_iff {a : SimpleClass C} {l : List (SimpleClass C)} :
    HasCompositionFactors X (a :: l) ↔ ∃ (Y : C) (i : Y ⟶ X) (_ : Mono i)
      (_ : Simple (cokernel i)), a = SimpleClass.mk (cokernel i) ∧ HasCompositionFactors Y l := by
  constructor
  · rintro ⟨⟨n, sub, h0, h1, hle, hs⟩, hl⟩
    rcases n with _ | n
    · simp at hl
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = sub (Fin.last n).castSucc := ⟨_, rfl⟩
    have hsubZ (j : Fin (n + 1)) : sub j.castSucc ≤ Z :=
      hZ ▸ Fin.monotone_iff_le_succ.2 hle (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j))
    have hsub (j : Fin (n + 1)) : sub j.castSucc =
        Subobject.mk ((Subobject.mk (Subobject.ofLE _ _ (hsubZ j))).arrow ≫ Z.arrow) :=
      (congrArg Subtype.val ((Subobject.subobjectOrderIso Z).right_inv ⟨_, hsubZ j⟩)).symm
    have hle' (j : Fin n) : Subobject.mk (Subobject.ofLE _ _ (hsubZ j.castSucc)) ≤
        Subobject.mk (Subobject.ofLE _ _ (hsubZ j.succ)) :=
      Subobject.mk_le_mk_of_comm (Subobject.ofLE _ _ (hle j.castSucc)) (by simp)
    have hs' (k : Fin (n + 1)) (j : Fin n) (hk : k = j.castSucc) :
        Nonempty (cokernel (Subobject.ofLE _ _ (hle k)) ≅
          cokernel (Subobject.ofLE _ _ (hle' j))) := by
      subst hk
      exact nonempty_cokernel_iso Z.arrow (hle j.castSucc) (hle' j) (hsub _) (hsub j.succ)
    have htop : Subobject.mk (Subobject.ofLE _ _ (hsubZ (Fin.last n))) = ⊤ := by
      subst hZ
      have : IsIso (Subobject.ofLE _ _ (hsubZ (Fin.last n))) := by
        rw [Subobject.ofLE_refl]
        infer_instance
      exact Subobject.isIso_iff_mk_eq_top _ |>.1 this
    have hlast (k : Fin (n + 1)) (hk : k = Fin.last n) :
        Nonempty (cokernel (Subobject.ofLE _ _ (hle k)) ≅ cokernel Z.arrow) := by
      subst hk
      exact nonempty_cokernel_iso_top Z.arrow (hle (Fin.last n)) (by rw [← htop]; exact hsub _) h1
    have hsimple : Simple (cokernel Z.arrow) :=
      have := hs (Fin.last n)
      Simple.of_iso (hlast _ rfl).some.symm
    rw [List.ofFn_succ, List.cons.injEq] at hl
    refine ⟨_, Z.arrow, inferInstance, hsimple,
      hl.1.trans (Quotient.sound (hlast _ (Fin.rev_zero n))),
      ⟨n, fun j => Subobject.mk (Subobject.ofLE _ _ (hsubZ j)), ?_, htop, hle', fun j => ?_⟩,
      hl.2.trans (congrArg List.ofFn (funext fun j => Quotient.sound (hs' _ _ (Fin.rev_succ j))))⟩
    · exact (Subobject.mk_eq_bot_iff_zero).2
        ((h0 ▸ isZero_underlying_bot X : IsZero (sub 0 : C)).eq_of_src _ _)
    · have := hs j.castSucc
      exact Simple.of_iso (hs' _ j rfl).some.symm
  · rintro ⟨Y, i, hi, hs, rfl, t, rfl⟩
    refine ⟨snoc i t, Eq.trans ?_ (List.ofFn_succ).symm⟩
    refine congrArg₂ List.cons (Quotient.sound ?_)
      (congrArg List.ofFn (funext fun j => Quotient.sound ?_))
    · obtain ⟨e⟩ := nonempty_snoc_last i t _ (Fin.rev_zero t.length)
      exact ⟨e.symm⟩
    · obtain ⟨e⟩ := nonempty_snoc_castSucc i t _ _ (Fin.rev_succ j)
      exact ⟨e.symm⟩

/-- Property. Isomorphic objects have the same sequences of composition factors. -/
theorem of_iso {l : List (SimpleClass C)} (h : HasCompositionFactors X l) (e : X ≅ Y) :
    HasCompositionFactors Y l := by
  cases l with
  | nil => exact nil_iff.2 ((nil_iff.1 h).of_iso e.symm)
  | cons a l =>
    obtain ⟨Z, i, hi, hs, rfl, hl⟩ := cons_iff.1 h
    have f : cokernel i ≅ cokernel (i ≫ e.hom) := cokernel.mapIso _ _ (Iso.refl Z) e (by simp)
    exact cons_iff.2 ⟨Z, i ≫ e.hom, inferInstance, Simple.of_iso f.symm, Quotient.sound ⟨f⟩, hl⟩

open ZeroObject in
/-- Property. The sequence with the class of a simple object `S` as its only entry belongs to the
objects isomorphic to `S`. -/
theorem singleton_iff (S : C) [Simple S] :
    HasCompositionFactors X [SimpleClass.mk S] ↔ Nonempty (X ≅ S) := by
  constructor
  · intro h
    obtain ⟨Y, i, hi, hs, h1, hl⟩ := cons_iff.1 h
    obtain ⟨e⟩ := Quotient.exact h1
    exact ⟨cokernelZeroIsoTarget.symm ≪≫ cokernelIsoOfEq ((nil_iff.1 hl).eq_of_src 0 i) ≪≫ e.symm⟩
  · rintro ⟨e⟩
    have f : cokernel (0 : (0 : C) ⟶ S) ≅ S := cokernelZeroIsoTarget
    exact of_iso (cons_iff.2 ⟨0, 0, inferInstance, Simple.of_iso f, Quotient.sound ⟨f.symm⟩,
      nil_iff.2 (isZero_zero C)⟩) e.symm

open Classical in
/-- The class of an object as a multiset: empty for an object that is not simple. -/
noncomputable def classOf (S : C) : Multiset (SimpleClass C) :=
  if _ : Simple S then {SimpleClass.mk S} else 0

theorem classOf_eq {S : C} (h : Simple S) : classOf S = {SimpleClass.mk S} :=
  dif_pos h

/-- Property (the Jordan–Hölder theorem). Two sequences of composition factors of one object are
permutations of each other. -/
theorem perm {l l' : List (SimpleClass C)} (h : HasCompositionFactors X l)
    (h' : HasCompositionFactors X l') : l.Perm l' := by
  have key (l : List (SimpleClass C)) (s : TensorCat.JordanHolderSeries X)
      (hl : l = List.ofFn fun i => SimpleClass.mk (h := s.simple_cokernel i.rev)
        (cokernel (Subobject.ofLE _ _ (s.le_succ i.rev)))) :
      (l : Multiset (SimpleClass C)) =
        ∑ i : Fin s.length, classOf (cokernel (Subobject.ofLE _ _ (s.le_succ i))) := by
    rw [hl, ← Fin.univ_val_map, ← Equiv.sum_comp Fin.revPerm, Finset.sum_eq_multiset_sum,
      ← Multiset.sum_map_singleton (Multiset.map _ _), Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun i _ => (classOf_eq (s.simple_cokernel i.rev)).symm)
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  rw [← Multiset.coe_eq_coe, key l s hs, key l' t ht]
  refine s.sum_eq classOf (fun S T hS hT ⟨e⟩ => ?_) t
  rw [classOf_eq hS, classOf_eq hT]
  exact congrArg _ (Quotient.sound ⟨e⟩)

/-- Link. The same notion in terms of `CategoryTheory.JordanHolderSeries` and its composition
factors. -/
theorem iff_exists_factor {l : List (SimpleClass C)} : HasCompositionFactors X l ↔
    ∃ s : CategoryTheory.JordanHolderSeries X, l = List.ofFn fun i : Fin s.length =>
      SimpleClass.mk (h := (s.step i.rev).2) (s.factor i.rev) :=
  ⟨fun ⟨s, h⟩ => ⟨⟨⟨s.length, s.sub, fun i => ⟨s.le_succ i, s.simple_cokernel i⟩⟩, s.sub_zero,
      s.sub_last⟩, h⟩,
    fun ⟨s, h⟩ => ⟨⟨s.length, s.toFun, s.head_eq_bot, s.last_eq_top, fun i => (s.step i).1,
      fun i => (s.step i).2⟩, h⟩⟩

/-- The number of times that `a` occurs in the list of the values of `f`. -/
theorem count_ofFn {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α) (a : α) :
    (List.ofFn f).count a = Nat.card {i // f i = a} := by
  rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_def, Finset.filter_val]
  simp only [eq_comm]

open Classical in
/-- Link. The number of times that the class of a simple object `S` occurs is the multiplicity
`[X : S]`. -/
theorem count_eq_compositionMultiplicity {l : List (SimpleClass C)} (h : HasCompositionFactors X l)
    (S : C) [Simple S] : (l.count (SimpleClass.mk S) : ℕ∞) = compositionMultiplicity X S := by
  have : Nonempty (CategoryTheory.JordanHolderSeries X) := ⟨(iff_exists_factor.1 h).choose⟩
  refine (ciInf_const (α := ℕ∞) (ι := CategoryTheory.JordanHolderSeries X)).symm.trans
    (iInf_congr fun t => ?_)
  rw [(h.perm (iff_exists_factor.2 ⟨t, rfl⟩)).count_eq, count_ofFn, Nat.cast_inj]
  exact Nat.card_congr (Fin.revPerm.subtypeEquiv fun i =>
    have : Simple (t.factor i.rev) := (t.step i.rev).2
    SimpleClass.mk_eq_mk_iff (t.factor i.rev) S)

end Abelian

section Flag

open FlagModule

/-- Example. The plane is a module over the endomorphisms that preserve the first axis. Its
composition factors are the quotient of the plane by the axis, at the top, and the axis. -/
theorem flag : HasCompositionFactors (ModuleCat.of flagEnd (ℚ × ℚ))
    [SimpleClass.mk (ModuleCat.of flagEnd ((ℚ × ℚ) ⧸ axis)),
      SimpleClass.mk (ModuleCat.of flagEnd axis)] := by
  have e : cokernel (ModuleCat.ofHom axis.subtype) ≅ ModuleCat.of flagEnd ((ℚ × ℚ) ⧸ axis) :=
    ModuleCat.cokernelIsoRangeQuotient _ ≪≫
      (Submodule.quotEquivOfEq _ _ axis.range_subtype).toModuleIso
  exact cons_iff.2 ⟨ModuleCat.of flagEnd axis, ModuleCat.ofHom axis.subtype,
    (ModuleCat.mono_iff_injective _).2 axis.injective_subtype, Simple.of_iso e,
    Quotient.sound ⟨e.symm⟩, (singleton_iff _).2 ⟨Iso.refl _⟩⟩

/-- Example. The two factors of this module do not occur in the other order: the axis is not a
quotient of the plane. -/
theorem not_flag_reverse : ¬ HasCompositionFactors (ModuleCat.of flagEnd (ℚ × ℚ))
    [SimpleClass.mk (ModuleCat.of flagEnd axis),
      SimpleClass.mk (ModuleCat.of flagEnd ((ℚ × ℚ) ⧸ axis))] := by
  intro h
  obtain ⟨Y, i, hi, hs, h1, -⟩ := cons_iff.1 h
  obtain ⟨e⟩ := Quotient.exact h1
  have h2 : cokernel.π i ≫ e.inv = 0 := ModuleCat.hom_ext (eq_zero_of_hom _)
  have h3 : cokernel.π i = 0 := by rw [← cancel_mono e.inv, h2, zero_comp]
  exact Simple.not_isZero (cokernel i) (IsZero.of_epi_eq_zero _ h3)

end Flag

end Published3.HasCompositionFactors
