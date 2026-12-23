import Canon.Hopf.DualHopfAlgebra
import Canon.RingTheory.Coalgebra.Coradical.Sanity
import Canon.RingTheory.HopfAlgebra.Pointed.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for pointed Hopf algebras

* Pointed means that every simple subcoalgebra is one-dimensional.
* Group algebras are pointed, and so is Sweedler's algebra, whose coradical is proper.
* The functions on the group of order three over the field with two elements are not pointed:
  their only group-like element is `1`, and some nonzero subcoalgebra misses it.
-/

noncomputable section

open Coalgebra TensorProduct

namespace HopfAlgebra.PointedBasicSanity

open CoradicalSanity

section General

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- A one-dimensional subcoalgebra is the line of a group-like element. -/
theorem exists_isGroupLikeElem_span_eq {D : Submodule k A} (hD : D.IsSubcoalgebra)
    (h1 : Module.finrank k D = 1) : ∃ g, IsGroupLikeElem k g ∧ D = Submodule.span k {g} := by
  obtain ⟨v, hv, hD'⟩ := finrank_eq_one_iff'.1 h1
  have hspan : ∀ y ∈ D, ∃ r : k, r • (v : A) = y := fun y hy => by
    obtain ⟨r, hr⟩ := hD' ⟨y, hy⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  have hle : Submodule.map₂ (TensorProduct.mk k A A) D D ≤
      Submodule.span k {(v : A) ⊗ₜ[k] (v : A)} := Submodule.map₂_le.2 fun a ha b hb => by
    obtain ⟨ra, rfl⟩ := hspan a ha
    obtain ⟨rb, rfl⟩ := hspan b hb
    rw [TensorProduct.mk_apply, TensorProduct.smul_tmul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hle (hD v v.2))
  have hcl := congrArg (TensorProduct.lid k A ∘ (counit (R := k) (A := A)).rTensor A) ha.symm
  simp at hcl
  have hne : (v : A) ≠ 0 := fun h0 => hv (Subtype.ext h0)
  have hac : a * counit (R := k) (v : A) = 1 := by
    refine smul_left_injective k hne ?_
    simp only [one_smul, mul_smul]
    exact hcl.symm
  refine ⟨a • (v : A), ⟨by rw [map_smul, smul_eq_mul, hac],
    by rw [map_smul, ← ha, TensorProduct.smul_tmul_smul, mul_smul]⟩, ?_⟩
  refine le_antisymm (fun y hy => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ v.2))
  obtain ⟨r, rfl⟩ := hspan y hy
  exact Submodule.mem_span_singleton.2 ⟨r * counit (R := k) (v : A), by
    rw [smul_smul, mul_assoc, mul_comm _ a, hac, mul_one]⟩

/-- Every group-like element lies in the coradical. -/
theorem span_groupLike_le_coradical :
    Submodule.span k {g : A | IsGroupLikeElem k g} ≤ coradical k A :=
  Submodule.span_le.2 fun g hg =>
    le_iSup₂ (f := fun (E : Submodule k A) (_ : E.IsSimpleSubcoalgebra) => E) _
      (isSimpleSubcoalgebra_span hg) (Submodule.mem_span_singleton_self g)

/-- A Hopf algebra is pointed exactly when every simple subcoalgebra is one-dimensional. -/
theorem isPointed_iff : HopfAlgebra.IsPointed k A ↔
    ∀ D : Submodule k A, D.IsSimpleSubcoalgebra → Module.finrank k D = 1 := by
  constructor
  · intro h D hD
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD.ne_bot
    have hle : D ≤ coradical k A :=
      le_iSup₂ (f := fun (E : Submodule k A) (_ : E.IsSimpleSubcoalgebra) => E) D hD
    have hxs : x ∈ Submodule.span k (Set.range (GroupLike.val (R := k) (A := A))) :=
      Submodule.span_mono (fun g (hg : IsGroupLikeElem k g) => Set.mem_range.2 ⟨(⟨g, hg⟩ : GroupLike k A), rfl⟩) (h ▸ hle hx)
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hxs
    have hc0 : c ≠ 0 := fun h0 => hx0 (by rw [← hc, h0, Finsupp.sum_zero_index])
    obtain ⟨g, hg⟩ := Finsupp.ne_iff.1 hc0
    have li := (linearIndep_groupLikeVal (R := k) (A := A)).linearIndepOn_id
    let b := Module.Basis.extend li
    have hin : ∀ g' : GroupLike k A, GroupLike.val g' ∈ li.extend (Set.subset_univ _) :=
      fun g' => Module.Basis.subset_extend li (Set.mem_range_self g')
    let φ : Module.Dual k A := b.coord ⟨GroupLike.val g, hin g⟩
    have hφ : ∀ g' : GroupLike k A, φ (GroupLike.val g') = Finsupp.single g' 1 g := by
      intro g'
      have hb : b ⟨GroupLike.val g', hin g'⟩ = GroupLike.val g' :=
        Module.Basis.extend_apply_self li ⟨GroupLike.val g', hin g'⟩
      show b.coord _ _ = _
      rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases hgg : g' = g
      · subst hgg
        rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne' hgg, Finsupp.single_eq_of_ne']
        exact fun hv => hgg (GroupLike.ext (congrArg Subtype.val hv))
    have hmem := contract_mem hD.isSubcoalgebra hx φ
    have hval : TensorProduct.lid k A (φ.rTensor A (comul x)) = c g • GroupLike.val g := by
      conv_lhs => rw [← hc]
      rw [map_finsuppSum, map_finsuppSum, map_finsuppSum]
      rw [Finsupp.sum, Finset.sum_eq_single g]
      · rw [map_smul, map_smul, map_smul, g.isGroupLikeElem_val.comul_eq_tmul_self,
          LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hφ, Finsupp.single_eq_same, one_smul]
      · intro g' _ hne
        rw [map_smul, map_smul, map_smul, g'.isGroupLikeElem_val.comul_eq_tmul_self,
          LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hφ, Finsupp.single_eq_of_ne' hne,
          zero_smul, smul_zero]
      · intro hgs
        rw [Finsupp.notMem_support_iff.1 hgs, zero_smul, map_zero, map_zero, map_zero]
    have hgD : GroupLike.val g ∈ D := (Submodule.smul_mem_iff D hg).1 (hval ▸ hmem)
    have hline := isSimpleSubcoalgebra_span g.isGroupLikeElem_val
    rcases hD.eq_bot_or_eq _ ((Submodule.span_singleton_le_iff_mem _ _).2 hgD)
      hline.isSubcoalgebra with h1 | h1
    · exact absurd h1 hline.ne_bot
    · rw [← h1]
      exact finrank_span_singleton g.isGroupLikeElem_val.ne_zero
  · intro h
    refine le_antisymm (iSup₂_le fun D hD => ?_) span_groupLike_le_coradical
    obtain ⟨g, hg, rfl⟩ := exists_isGroupLikeElem_span_eq hD.isSubcoalgebra (h D hD)
    exact Submodule.span_mono (by simpa using hg)

end General

/-- Every group algebra is pointed. -/
theorem isPointed_monoidAlgebra (k G : Type*) [Field k] [Group G] :
    HopfAlgebra.IsPointed k (MonoidAlgebra k G) := by
  have hspan : Submodule.span k {g : MonoidAlgebra k G | IsGroupLikeElem k g} = ⊤ :=
    eq_top_iff.2 ((MonoidAlgebra.basis G k).span_eq.symm.le.trans (Submodule.span_mono (by
      rintro _ ⟨g, rfl⟩
      rw [MonoidAlgebra.basis_apply]
      exact MonoidAlgebra.isGroupLikeElem_single_one g)))
  exact le_antisymm (le_top.trans hspan.ge) span_groupLike_le_coradical

section Sweedler

open Hopf Hopf.Sweedler

/-- Sweedler's algebra is pointed. -/
theorem isPointed_sweedler : HopfAlgebra.IsPointed ℚ (Sweedler ℚ) := by
  refine isPointed_iff.2 fun D hD => ?_
  rcases one_mem_or_g_mem hD.isSubcoalgebra hD.ne_bot with h | h
  · rcases hD.eq_bot_or_eq _ ((Submodule.span_singleton_le_iff_mem _ _).2 h)
      isSimpleSubcoalgebra_span_one.isSubcoalgebra with h1 | h1
    · exact absurd h1 isSimpleSubcoalgebra_span_one.ne_bot
    · rw [← h1]
      exact finrank_span_singleton isGroupLikeElem_one_and_g.1.ne_zero
  · rcases hD.eq_bot_or_eq _ ((Submodule.span_singleton_le_iff_mem _ _).2 h)
      (isSimpleSubcoalgebra_span isGroupLikeElem_one_and_g.2).isSubcoalgebra with h1 | h1
    · exact absurd h1 (isSimpleSubcoalgebra_span isGroupLikeElem_one_and_g.2).ne_bot
    · rw [← h1]
      exact finrank_span_singleton isGroupLikeElem_one_and_g.2.ne_zero

/-- The coradical of Sweedler's algebra is proper. -/
theorem coradical_sweedler_ne_top : coradical ℚ (Sweedler ℚ) ≠ ⊤ := by
  intro h
  have hle : coradical ℚ (Sweedler ℚ) ≤ LinearMap.ker (coeffXLin : Sweedler ℚ →ₗ[ℚ] ℚ) := by
    refine iSup₂_le fun D hD => ?_
    obtain ⟨y, hy, rfl⟩ := exists_isGroupLikeElem_span_eq hD.isSubcoalgebra
      (isPointed_iff.1 isPointed_sweedler D hD)
    rcases one_mem_or_g_mem hD.isSubcoalgebra hD.ne_bot with h1 | h1
    all_goals
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp [Sweedler.ext_iff] at hr
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      have := congrArg coeffXLin hr
      rw [map_smul, smul_eq_mul] at this
      simpa [hr0] using this
  have hx : (x : Sweedler ℚ) ∈ LinearMap.ker (coeffXLin : Sweedler ℚ →ₗ[ℚ] ℚ) :=
    hle (h ▸ Submodule.mem_top)
  simp at hx

end Sweedler

section NotPointed

/-- The group of order three. -/
abbrev C₃ : Type := Multiplicative (ZMod 3)

/-- The field with two elements. -/
abbrev F₂ : Type := ZMod 2

instance : Module.Finite F₂ (MonoidAlgebra F₂ C₃) :=
  Module.Finite.of_basis (MonoidAlgebra.basis C₃ F₂)

/-- The functions on the group of order three over the field with two elements. -/
abbrev ThreeFunctions : Type := Hopf.Dual F₂ (MonoidAlgebra F₂ C₃)

/-- The only group-like function is `1`. -/
theorem eq_one_of_isGroupLikeElem {f : ThreeFunctions} (hf : IsGroupLikeElem F₂ f) : f = 1 := by
  have hmul : ∀ a b, f (a * b) = f a * f b := fun a b => by
    rw [← Hopf.Dual.dualDistrib_comul_tmul F₂ _ f a b,
      show Hopf.Dual.comul F₂ _ f = f ⊗ₜ f from hf.comul_eq_tmul_self,
      Hopf.Dual.dualDistrib_tmul]
  have h1 : f 1 = 1 := hf.counit_eq_one
  refine (Hopf.Dual.linearEquiv F₂ _).injective ((MonoidAlgebra.basis C₃ F₂).ext (f₁ := Hopf.Dual.linearEquiv F₂ _ f)
    (f₂ := Hopf.Dual.linearEquiv F₂ _ 1) fun x => ?_)
  rw [Hopf.Dual.linearEquiv_apply, Hopf.Dual.linearEquiv_apply, Hopf.Dual.one_apply,
    MonoidAlgebra.basis_apply]
  have hx : f (MonoidAlgebra.single x 1) * f (MonoidAlgebra.single x⁻¹ 1) = 1 := by
    rw [← hmul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul]
    exact h1
  have key : ∀ r s : F₂, r * s = 1 → r = 1 := by decide
  rw [key _ _ hx]
  simp

/-- The sum of the group elements. -/
def norm : MonoidAlgebra F₂ C₃ := ∑ x : C₃, MonoidAlgebra.single x 1

theorem mul_norm (a : MonoidAlgebra F₂ C₃) : a * norm = counit (R := F₂) a • norm := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, ha, hb, map_add, add_smul]
  | single x r =>
    simp only [norm, Finset.mul_sum, Finset.smul_sum, MonoidAlgebra.single_mul_single, mul_one,
      MonoidAlgebra.counit_single, CommSemiring.counit_apply, MonoidAlgebra.smul_single,
      smul_eq_mul]
    exact Fintype.sum_bijective (x * ·) (Group.mulLeft_bijective x) _ _ fun _ => rfl

theorem counit_norm : counit (R := F₂) norm = 1 := by
  simp [norm]
  decide

theorem one_apply_norm : (1 : ThreeFunctions) norm = 1 := by
  rw [Hopf.Dual.one_apply, counit_norm]

/-- The functions vanishing on the sum of the group elements. -/
def vanishing : Submodule F₂ ThreeFunctions where
  carrier := {f | f norm = 0}
  add_mem' {f g} hf hg := by simp_all
  zero_mem' := by simp
  smul_mem' c f hf := by simp_all

/-- The projection `f ↦ f - f(N) • 1` onto the functions vanishing on `N`. -/
def proj : ThreeFunctions →ₗ[F₂] ThreeFunctions where
  toFun f := f - f norm • (1 : ThreeFunctions)
  map_add' f g := by simp [add_smul]; abel
  map_smul' c f := by simp [smul_sub, smul_smul]

theorem proj_apply (f : ThreeFunctions) (a : MonoidAlgebra F₂ C₃) :
    proj f a = f a - f norm * counit (R := F₂) a := by
  show (f - f norm • (1 : ThreeFunctions)) a = _
  simp

theorem proj_mem (f : ThreeFunctions) : proj f ∈ vanishing := by
  show (f - f norm • (1 : ThreeFunctions)) norm = 0
  simp [counit_norm]

theorem isSubcoalgebra_vanishing : vanishing.IsSubcoalgebra := by
  intro f hf
  have hfix : TensorProduct.map proj proj (comul f) = comul (R := F₂) f := by
    refine Hopf.Dual.tensor_ext fun a b => ?_
    have key : ∀ t, Hopf.Dual.dualDistrib F₂ _ (TensorProduct.map proj proj t) (a ⊗ₜ b) =
        Hopf.Dual.dualDistrib F₂ _ t
          ((a - counit (R := F₂) a • norm) ⊗ₜ (b - counit (R := F₂) b • norm)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t s ht hs => simp only [map_add, LinearMap.add_apply, ht, hs]
      | tmul g h =>
        simp [TensorProduct.map_tmul, Hopf.Dual.dualDistrib_tmul, proj_apply, mul_comm]
    rw [key]
    refine ((Hopf.Dual.dualDistrib_comul_tmul F₂ _ f _ _).trans ?_).trans
      (Hopf.Dual.dualDistrib_comul_tmul F₂ _ f a b).symm
    have hN : f norm = 0 := hf
    have ha : ∀ c, f (c * norm) = 0 := fun c => by rw [mul_norm, map_smul, hN, smul_zero]
    have hb : f (norm * b) = 0 := by
      rw [mul_comm]
      exact ha b
    simp [sub_mul, mul_sub, ha, hb]
  rw [← hfix]
  generalize comul (R := F₂) f = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t s ht hs => rw [map_add]; exact add_mem ht hs
  | tmul g h => exact Submodule.apply_mem_map₂ _ (proj_mem g) (proj_mem h)

theorem vanishing_ne_bot : vanishing ≠ ⊥ := by
  intro hbot
  let x : C₃ := Multiplicative.ofAdd 1
  let f : ThreeFunctions :=
    (Hopf.Dual.linearEquiv F₂ _).symm ((MonoidAlgebra.basis C₃ F₂).coord x)
  have h0 : proj f = 0 := (Submodule.mem_bot F₂).1 (hbot ▸ proj_mem f)
  have h1 := congrArg (fun f : ThreeFunctions => f (MonoidAlgebra.single 1 1)) h0
  simp [f, proj, norm, x, ← MonoidAlgebra.basis_apply, Finsupp.single_apply] at h1
  simp [MonoidAlgebra.basis_apply] at h1

/-- The functions on the group of order three over the field with two elements are not
pointed. -/
theorem not_isPointed_threeFunctions : ¬ HopfAlgebra.IsPointed F₂ ThreeFunctions := by
  intro hp
  obtain ⟨E, ⟨hE, hE0, hEle⟩, hmin⟩ :=
    (wellFounded_lt (α := Submodule F₂ ThreeFunctions)).has_min
      {E | E.IsSubcoalgebra ∧ E ≠ ⊥ ∧ E ≤ vanishing}
      ⟨vanishing, isSubcoalgebra_vanishing, vanishing_ne_bot, le_rfl⟩
  have hs : E.IsSimpleSubcoalgebra := ⟨hE, hE0, fun E' hle hE' =>
    or_iff_not_imp_left.2 fun h => eq_of_le_of_not_lt hle fun hlt =>
      hmin E' ⟨hE', h, hle.trans hEle⟩ hlt⟩
  have h1 := (isPointed_iff (k := F₂) (A := ThreeFunctions)).1 hp E hs
  obtain ⟨g, hg, hgE⟩ := exists_isGroupLikeElem_span_eq (k := F₂) (A := ThreeFunctions)
    (D := E) hE h1
  have hgv : g ∈ vanishing := by
    apply hEle
    rw [hgE]
    exact Submodule.mem_span_singleton_self g
  have h0 : g norm = 0 := hgv
  rw [eq_one_of_isGroupLikeElem hg, one_apply_norm] at h0
  exact one_ne_zero h0

end NotPointed

end HopfAlgebra.PointedBasicSanity

end
