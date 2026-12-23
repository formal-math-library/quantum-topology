import Canon.RingTheory.SimpleModule.CompositionSeries
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Field.ZMod

universe u v

namespace Module

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

namespace Filtration

private lemma mem_le_rel {A B : Submodule R M} (h : A ≤ B) :
    (A, B) ∈ {(A, B) : Submodule R M × Submodule R M | A ≤ B} := h

variable (R M) in
/-- The one-step filtration `0 ≤ M`. -/
def oneStep : Filtration R M where
  toRelSeries := ⟨1, ![⊥, ⊤], fun i => by fin_cases i; exact mem_le_rel bot_le⟩
  head_eq_bot := rfl
  last_eq_top := rfl

variable (R M) in
/-- A module has a filtration of length `0` exactly when it is the zero module. -/
theorem exists_length_eq_zero_iff :
    (∃ F : Filtration R M, F.toRelSeries.length = 0) ↔ Subsingleton M := by
  rw [← Submodule.subsingleton_iff R, ← subsingleton_iff_bot_eq_top]
  constructor
  · rintro ⟨F, hF⟩
    rw [← F.head_eq_bot, ← F.last_eq_top]
    simp only [RelSeries.head, RelSeries.last]
    congr 1
    ext
    simp only [Fin.coe_ofNat_eq_mod, hF, zero_add, Nat.mod_succ, Fin.val_last]
  · intro h
    exact ⟨⟨RelSeries.singleton _ ⊥, rfl, h⟩, rfl⟩

variable (R M) in
/-- Filtrations may repeat a step: every module has the filtration `0 ≤ 0 ≤ M`. -/
theorem exists_repeated_step :
    ∃ F : Filtration R M, F.toRelSeries.length = 2 ∧ F.toRelSeries 0 = ⊥ ∧ F.toRelSeries 1 = ⊥ :=
  ⟨⟨⟨2, ![⊥, ⊥, ⊤], fun i => by fin_cases i <;> exact mem_le_rel bot_le⟩, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- A filtration is a composition series exactly when each step is a cover `M_i ⋖ M_{i+1}`, the
condition of Mathlib's `CompositionSeries (Submodule R M)`. -/
theorem isCompositionSeries_iff_covBy (F : Filtration R M) :
    F.IsCompositionSeries ↔
      ∀ i : Fin F.toRelSeries.length, F.toRelSeries i.castSucc ⋖ F.toRelSeries i.succ := by
  unfold IsCompositionSeries
  exact forall_congr' fun i => (covBy_iff_quot_is_simple (A := F.toRelSeries i.castSucc)
    (B := F.toRelSeries i.succ) (F.toRelSeries.step i)).symm

variable (R M) in
/-- The filtration `0 ≤ M` is a composition series exactly when `M` is simple. -/
theorem oneStep_isCompositionSeries_iff :
    (oneStep R M).IsCompositionSeries ↔ IsSimpleModule R M := by
  rw [isCompositionSeries_iff_covBy, isSimpleModule_iff, isSimpleOrder_iff_isCoatom_bot,
    ← covBy_top_iff]
  refine ⟨fun h => h ⟨0, Nat.one_pos⟩, fun h i => ?_⟩
  rcases i with ⟨_ | k, hk⟩
  · exact h
  · exact absurd hk (show ¬ (k + 1 < 1) by omega)

/-- In the zero module a filtration is a composition series exactly when it has length `0`: the
zero module is not simple, so a repeated step is never a composition factor. -/
theorem isCompositionSeries_iff_length_eq_zero [Subsingleton M] (F : Filtration R M) :
    F.IsCompositionSeries ↔ F.toRelSeries.length = 0 := by
  constructor
  · intro h
    by_contra hne
    have := h ⟨0, Nat.pos_of_ne_zero hne⟩
    obtain ⟨x, y, hxy⟩ :=
      (IsSimpleModule.nontrivial R (F.Factor ⟨0, Nat.pos_of_ne_zero hne⟩)).exists_pair_ne
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact hxy (congrArg _ (Subtype.ext (Subsingleton.elim _ _)))
  · intro h i
    have := i.2
    omega

/-- Over a field `K`, the filtration `0 ≤ K²` is not a composition series. -/
theorem not_isCompositionSeries_oneStep_prod (K : Type*) [Field K] :
    ¬ (oneStep K (K × K)).IsCompositionSeries := by
  rw [oneStep_isCompositionSeries_iff]
  intro h
  rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range (LinearMap.inl K K K)) with h0 | h0
  · have h10 : ((1 : K), (0 : K)) ∈ LinearMap.range (LinearMap.inl K K K) := ⟨1, rfl⟩
    rw [h0, Submodule.mem_bot] at h10
    exact one_ne_zero (congrArg Prod.fst h10)
  · have h01 : ((0 : K), (1 : K)) ∈ LinearMap.range (LinearMap.inl K K K) := by
      rw [h0]; exact Submodule.mem_top
    obtain ⟨x, hx⟩ := h01
    exact zero_ne_one (congrArg Prod.snd hx)

end Filtration

variable (R M) in
/-- The first step of the radical series is Mathlib's Jacobson radical of the module. -/
theorem radicalSeries_one : radicalSeries R M 1 = Module.jacobson R M := by
  show (⊤ : Submodule R M) ⊓ sInf {N | N ⋖ ⊤} = sInf {N | IsCoatom N}
  simp only [top_inf_eq, covBy_top_iff]

private lemma radicalSeries_succ_le (j : ℕ) : radicalSeries R M (j + 1) ≤ radicalSeries R M j :=
  inf_le_left

private lemma submodule_le (D : LoewyDiagram R M) {j : ℕ} (a : D.Node j) :
    D.submodule a ≤ radicalSeries R M j :=
  ((le_iSup (fun b : D.Node j => D.submodule b) a).trans le_sup_right).trans
    (D.sup_submodule j).le

private lemma radicalSeries_succ_eq_bot [IsSimpleModule R M] :
    ∀ j, radicalSeries R M (j + 1) = ⊥
  | 0 => by
    show (⊤ : Submodule R M) ⊓ sInf {N | N ⋖ ⊤} = ⊥
    exact le_bot_iff.mp (inf_le_right.trans (sInf_le bot_covBy_top))
  | j + 1 => le_bot_iff.mp ((radicalSeries_succ_le (j + 1)).trans (radicalSeries_succ_eq_bot j).le)

namespace LoewyDiagram

/-- Every Loewy diagram of a simple module is a single node, in layer `0`, with no
arrows. -/
theorem single_node_of_isSimpleModule [IsSimpleModule R M] (D : LoewyDiagram R M) :
    Nonempty (D.Node 0) ∧ Subsingleton (D.Node 0) ∧ (∀ j, IsEmpty (D.Node (j + 1))) ∧
      ∀ j (a : D.Node j) (b : D.Node (j + 1)), ¬ D.Arrow a b := by
  have hrad := radicalSeries_succ_eq_bot (R := R) (M := M)
  have htop : ∀ a : D.Node 0, D.submodule a = ⊤ := fun a =>
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left (by
      have h := D.covBy_submodule a
      rw [hrad 0] at h
      exact h.lt.ne')
  have hempty : ∀ j, IsEmpty (D.Node (j + 1)) := fun j => ⟨fun a => by
    have h1 := D.covBy_submodule a
    have h2 := submodule_le D a
    rw [hrad (j + 1)] at h1
    rw [hrad j] at h2
    exact h1.lt.ne' (le_bot_iff.mp h2)⟩
  refine ⟨?_, ⟨fun a b => ?_⟩, hempty, fun j _ b => ((hempty j).false b).elim⟩
  · rcases isEmpty_or_nonempty (D.Node 0) with h | h
    · have h0 := D.sup_submodule 0
      rw [iSup_of_empty, hrad 0, sup_bot_eq] at h0
      exact absurd h0 bot_ne_top
    · exact h
  · by_contra hab
    have hb : D.submodule b ≤ ⨆ (b' : D.Node 0) (_ : b' ≠ a), D.submodule b' :=
      le_iSup₂_of_le b (Ne.symm hab) le_rfl
    have key : (⊤ : Submodule R M) ≤ ⊥ := by
      calc (⊤ : Submodule R M) = D.submodule a ⊓ D.submodule b := by
            rw [htop a, htop b, inf_idem]
        _ ≤ D.submodule a ⊓
            (radicalSeries R M (0 + 1) ⊔ ⨆ (b' : D.Node 0) (_ : b' ≠ a), D.submodule b') :=
          inf_le_inf_left _ (hb.trans le_sup_right)
        _ = radicalSeries R M (0 + 1) := D.inf_submodule 0 a
        _ = ⊥ := hrad 0
    exact bot_ne_top (le_bot_iff.mp key).symm

/-- A simple module has a Loewy diagram (one node in layer `0`). -/
theorem nonempty_of_isSimpleModule [IsSimpleModule R M] : Nonempty (LoewyDiagram R M) := by
  have hrad := radicalSeries_succ_eq_bot (R := R) (M := M)
  exact ⟨{
    Node := fun j => {_u : PUnit.{v + 1} // j = 0}
    submodule := fun _ => ⊤
    covBy_submodule := by
      rintro j ⟨_, rfl⟩
      rw [hrad 0]
      exact bot_covBy_top
    sup_submodule := by
      rintro (_ | j)
      · exact le_antisymm le_top (le_sup_of_le_right (le_iSup_of_le ⟨PUnit.unit, rfl⟩ le_top))
      · rw [hrad (j + 1), hrad j]
        exact le_bot_iff.mp (sup_le le_rfl (iSup_le fun a => absurd a.2 (Nat.succ_ne_zero j)))
    inf_submodule := by
      rintro j ⟨u, rfl⟩
      exact le_antisymm (inf_le_right.trans (sup_le le_rfl (iSup₂_le fun b hb =>
        absurd (Subtype.ext (Subsingleton.elim _ _)) hb))) (le_inf le_top le_sup_left)
    exhaustive := ⟨1, hrad 0⟩ }⟩

end LoewyDiagram

section Card

/-- Over a finite module, `A ≤ B` is a cover when `B` has twice as many elements as `A`. -/
private lemma covBy_of_card_eq_two_mul [Finite M] {A B : Submodule R M} (h : A ≤ B)
    (hcard : Nat.card B = 2 * Nat.card A) : A ⋖ B := by
  have hA : 0 < Nat.card A := Nat.card_pos
  refine ⟨lt_of_le_of_ne h fun hAB => ?_, fun N hAN hNB => ?_⟩
  · subst hAB
    omega
  · obtain ⟨k, hk⟩ := AddSubgroup.card_dvd_of_le (H := A.toAddSubgroup) (K := N.toAddSubgroup)
      hAN.le
    obtain ⟨l, hl⟩ := AddSubgroup.card_dvd_of_le (H := N.toAddSubgroup) (K := B.toAddSubgroup)
      hNB.le
    change Nat.card N = Nat.card A * k at hk
    change Nat.card B = Nat.card N * l at hl
    have hkl : k * l = 2 := by
      rw [hl, hk, mul_assoc, mul_comm 2] at hcard
      exact Nat.eq_of_mul_eq_mul_left hA hcard
    have hk2 : k ≤ 2 := Nat.le_of_dvd two_pos ⟨l, hkl.symm⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · omega
    · refine hAN.ne (Submodule.toAddSubgroup_injective ?_)
      exact AddSubgroup.eq_of_le_of_card_ge hAN.le (by change Nat.card N ≤ Nat.card A; omega)
    · refine hNB.ne (Submodule.toAddSubgroup_injective ?_)
      exact AddSubgroup.eq_of_le_of_card_ge hNB.le (by change Nat.card B ≤ Nat.card N; omega)

/-- `|B| = |B / A| · |A|` for submodules `A ≤ B` of a finite module. -/
private lemma card_eq_card_quotient_mul_card [Finite M] {A B : Submodule R M} (h : A ≤ B) :
    Nat.card B = Nat.card (B ⧸ A.comap B.subtype) * Nat.card A := by
  rw [← Nat.card_congr (Submodule.comapSubtypeEquivOfLe h).toEquiv]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (A.comap B.subtype).toAddSubgroup

end Card

namespace LoewyDiagram

/-- Every node of every Loewy diagram presents a simple module `D.submodule a / rad^{j+1} M`. -/
theorem isSimpleModule_factor (D : LoewyDiagram R M) {j : ℕ} (a : D.Node j) :
    IsSimpleModule R (D.Factor a) :=
  (covBy_iff_quot_is_simple (D.covBy_submodule a).le).mp (D.covBy_submodule a)

end LoewyDiagram

section ZMod4

/-- The ideal `2ℤ/4` of `ℤ/4`, as a submodule of `ℤ/4` over itself. -/
private abbrev two : Submodule (ZMod 4) (ZMod 4) := Submodule.span (ZMod 4) {2}

private lemma mem_two_iff (x : ZMod 4) : x ∈ two ↔ x = 0 ∨ x = 2 := by
  rw [Submodule.mem_span_singleton]
  revert x
  decide

private lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x
  decide

private lemma submodule_zmod4 (N : Submodule (ZMod 4) (ZMod 4)) : N = ⊥ ∨ N = two ∨ N = ⊤ := by
  by_cases h1 : (1 : ZMod 4) ∈ N
  · exact Or.inr (Or.inr (Submodule.eq_top_iff'.mpr fun x => by simpa using N.smul_mem x h1))
  have h3 : (3 : ZMod 4) ∉ N := fun h3 => h1 (by
    have h := N.smul_mem 3 h3
    rwa [show (3 : ZMod 4) • (3 : ZMod 4) = 1 by decide] at h)
  by_cases h2 : (2 : ZMod 4) ∈ N
  · refine Or.inr (Or.inl (Submodule.ext fun x => ?_))
    rw [mem_two_iff]
    rcases zmod4_cases x with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => Or.inl rfl, fun _ => N.zero_mem⟩
    · exact ⟨fun h => absurd h h1, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => Or.inr rfl, fun _ => h2⟩
    · exact ⟨fun h => absurd h h3, fun h => absurd h (by decide)⟩
  · refine Or.inl ((Submodule.eq_bot_iff N).mpr fun x hx => ?_)
    rcases zmod4_cases x with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hx h1
    · exact absurd hx h2
    · exact absurd hx h3

private lemma two_ne_bot : two ≠ ⊥ := fun h => by
  have h2 : (2 : ZMod 4) ∈ two := (mem_two_iff 2).mpr (Or.inr rfl)
  rw [h, Submodule.mem_bot] at h2
  exact absurd h2 (by decide)

private lemma two_ne_top : two ≠ ⊤ := fun h => by
  have h1 : (1 : ZMod 4) ∈ two := by rw [h]; exact Submodule.mem_top
  exact absurd ((mem_two_iff 1).mp h1) (by decide)

private lemma two_covBy_top : two ⋖ ⊤ :=
  ⟨lt_top_iff_ne_top.mpr two_ne_top, fun ⦃N⦄ h1 h2 => by
    rcases submodule_zmod4 N with rfl | rfl | rfl
    · exact not_lt_bot h1
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2⟩

private lemma bot_covBy_two : ⊥ ⋖ two :=
  ⟨bot_lt_iff_ne_bot.mpr two_ne_bot, fun ⦃N⦄ h1 h2 => by
    rcases submodule_zmod4 N with rfl | rfl | rfl
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
    · exact not_top_lt h2⟩

private lemma radicalSeries_zmod4_one : radicalSeries (ZMod 4) (ZMod 4) 1 = two := by
  show (⊤ : Submodule (ZMod 4) (ZMod 4)) ⊓ sInf {N | N ⋖ ⊤} = two
  rw [top_inf_eq]
  refine le_antisymm (sInf_le two_covBy_top) (le_sInf fun N hN => ?_)
  rcases submodule_zmod4 N with rfl | rfl | rfl
  · exact ((show (⊥ : Submodule (ZMod 4) (ZMod 4)) ⋖ ⊤ from hN).2
      (bot_lt_iff_ne_bot.mpr two_ne_bot) (lt_top_iff_ne_top.mpr two_ne_top)).elim
  · exact le_rfl
  · exact (lt_irrefl _ (show (⊤ : Submodule (ZMod 4) (ZMod 4)) ⋖ ⊤ from hN).lt).elim

private lemma radicalSeries_zmod4_two : radicalSeries (ZMod 4) (ZMod 4) 2 = ⊥ := by
  show radicalSeries (ZMod 4) (ZMod 4) 1 ⊓ sInf {N | N ⋖ radicalSeries (ZMod 4) (ZMod 4) 1} = ⊥
  rw [radicalSeries_zmod4_one]
  exact le_bot_iff.mp (inf_le_right.trans (sInf_le bot_covBy_two))

private lemma radicalSeries_zmod4_add_two : ∀ j, radicalSeries (ZMod 4) (ZMod 4) (j + 2) = ⊥
  | 0 => radicalSeries_zmod4_two
  | j + 1 =>
    le_bot_iff.mp ((radicalSeries_succ_le (j + 2)).trans (radicalSeries_zmod4_add_two j).le)

/-- The Loewy diagram of `ℤ/4` over itself: one node in each of the layers `0` and `1`, carried by
`rad⁰ = ℤ/4` and `rad¹ = 2ℤ/4`. -/
def zmod4Diagram : LoewyDiagram (ZMod 4) (ZMod 4) where
  Node j := {_u : Unit // j < 2}
  submodule {j} _ := radicalSeries (ZMod 4) (ZMod 4) j
  covBy_submodule := by
    rintro j ⟨_, hj⟩
    rcases j with _ | _ | j
    · rw [radicalSeries_zmod4_one]
      exact two_covBy_top
    · rw [radicalSeries_zmod4_two, radicalSeries_zmod4_one]
      exact bot_covBy_two
    · omega
  sup_submodule := by
    intro j
    rcases Nat.lt_or_ge j 2 with hj | hj
    · exact le_antisymm (sup_le (radicalSeries_succ_le j) (iSup_le fun _ => le_rfl))
        (le_sup_of_le_right (le_iSup_of_le ⟨(), hj⟩ le_rfl))
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      rw [radicalSeries_zmod4_add_two (k + 1), radicalSeries_zmod4_add_two k]
      exact le_bot_iff.mp (sup_le le_rfl (iSup_le fun a => absurd a.2 (by omega)))
  inf_submodule := by
    rintro j ⟨u, hj⟩
    exact le_antisymm (inf_le_right.trans (sup_le le_rfl (iSup₂_le fun b hb =>
      absurd (Subtype.ext (Subsingleton.elim _ _)) hb)))
      (le_inf (radicalSeries_succ_le j) le_sup_left)
  exhaustive := ⟨2, radicalSeries_zmod4_two⟩

/-- In the Loewy diagram of `ℤ/4` there is an arrow from the head `ℤ/2` (layer `0`) to the socle
`ℤ/2` (layer `1`): the extension `0 → 2ℤ/4 → ℤ/4 → ℤ/2 → 0` does not split. -/
theorem LoewyDiagram.zmod4_arrow :
    ∃ (a : zmod4Diagram.Node 0) (b : zmod4Diagram.Node 1), zmod4Diagram.Arrow a b := by
  refine ⟨(⟨(), by decide⟩ : {_u : Unit // 0 < 2}), (⟨(), by decide⟩ : {_u : Unit // 1 < 2}), ?_⟩
  rintro ⟨N, h1, h2⟩
  have hc : ∀ b : zmod4Diagram.Node 1, zmod4Diagram.complement b = ⊥ := fun b =>
    le_bot_iff.mp (sup_le radicalSeries_zmod4_two.le (iSup₂_le fun b' hb' =>
      absurd (Subtype.ext (Subsingleton.elim _ _)) hb'))
  rw [radicalSeries_zmod4_one] at h1 h2
  have h1' : N ⊓ two = ⊥ := h1.trans (hc _)
  have h2' : N ⊔ two = ⊤ := h2
  rcases submodule_zmod4 N with rfl | rfl | rfl
  · rw [bot_sup_eq] at h2'
    exact two_ne_top h2'
  · rw [inf_idem] at h1'
    exact two_ne_bot h1'
  · rw [top_inf_eq] at h1'
    exact two_ne_bot h1'

private lemma card_two : Nat.card two = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight mem_two_iff), Nat.card_eq_fintype_card]
  rfl

private lemma card_top_zmod4 : Nat.card (⊤ : Submodule (ZMod 4) (ZMod 4)) = 4 := by
  rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_zmod]

/-- Each of the two factors of the Loewy diagram of `ℤ/4` (its head and its socle) has two
elements. -/
theorem LoewyDiagram.zmod4_card_factor :
    ∀ j (a : zmod4Diagram.Node j), Nat.card (zmod4Diagram.Factor a) = 2 := by
  rintro j ⟨u, hj⟩
  have h : Nat.card (zmod4Diagram.submodule ⟨u, hj⟩) = Nat.card (zmod4Diagram.Factor ⟨u, hj⟩) *
      Nat.card (radicalSeries (ZMod 4) (ZMod 4) (j + 1)) :=
    card_eq_card_quotient_mul_card (zmod4Diagram.covBy_submodule ⟨u, hj⟩).le
  have hbot : Nat.card (⊥ : Submodule (ZMod 4) (ZMod 4)) = 1 := Nat.card_unique
  rcases j with _ | _ | j
  · change Nat.card (⊤ : Submodule (ZMod 4) (ZMod 4)) = _ at h
    rw [card_top_zmod4, radicalSeries_zmod4_one, card_two] at h
    omega
  · change Nat.card (radicalSeries (ZMod 4) (ZMod 4) 1) = _ at h
    rw [radicalSeries_zmod4_one, radicalSeries_zmod4_two, card_two, hbot] at h
    omega
  · omega

/-- The composition series `0 ⊂ 2ℤ/4 ⊂ ℤ/4` of `ℤ/4` over itself, as a filtration of length `2`
with steps `⊥`, `2ℤ/4`, `⊤`: a non-split extension of the simple module `ℤ/2` by itself.

See more: Ridout–Saint-Aubin, *Standard modules, induction and the structure of the Temperley–Lieb
algebra*, Appendix B, Equation (B.3), p. 48, which defines a filtration of a module as a chain
of submodules. The source's own composition series, Corollary 7.4 (p. 33), has the same shape.
The source's first theorem about composition series, Jordan–Hölder (Theorem B.4, p. 49), is
proved for this example as `zmod4Series_jordanHolder`; that it differs from the one-step
filtration `0 ⊂ ℤ/4` is `zmod4Series_one_ne`. -/
def zmod4Series : Filtration (ZMod 4) (ZMod 4) where
  toRelSeries := ⟨2, ![⊥, two, ⊤], fun i => by
    fin_cases i
    · exact Filtration.mem_le_rel bot_le
    · exact Filtration.mem_le_rel le_top⟩
  head_eq_bot := rfl
  last_eq_top := rfl

/-- `zmod4Series` has length `2`: it is a two-step filtration, not the one-step `0 ⊂ ℤ/4`. -/
theorem zmod4Series_length : zmod4Series.toRelSeries.length = 2 := rfl

/-- The middle term of `zmod4Series` is `2ℤ/4`, which is neither `0` nor `ℤ/4`. -/
theorem zmod4Series_one_ne : zmod4Series.toRelSeries 1 ≠ ⊥ ∧ zmod4Series.toRelSeries 1 ≠ ⊤ :=
  ⟨two_ne_bot, two_ne_top⟩

/-- `0 ⊂ 2ℤ/4 ⊂ ℤ/4` is a composition series: both factors `2ℤ/4 / 0` and `ℤ/4 / 2ℤ/4` are simple
modules (each is `ℤ/2`), so `ℤ/4` has the two composition factors `ℤ/2`, `ℤ/2`. -/
theorem zmod4Series_isCompositionSeries : zmod4Series.IsCompositionSeries := by
  rw [Filtration.isCompositionSeries_iff_covBy]
  rintro ⟨_ | _ | k, hk⟩
  · exact bot_covBy_two
  · exact two_covBy_top
  · exact absurd hk (show ¬ (k + 1 + 1 < 2) by omega)

/-- Jordan–Hölder (Theorem B.4, p. 49) for the example `zmod4Series`: any two composition
series have the same length and isomorphic composition factors up to reordering. Every
composition series of `ℤ/4` over itself has length `2` and the composition factors of
`zmod4Series`. Would fail if composition series admitted repeated steps (then
`0 ⊆ 0 ⊆ 2ℤ/4 ⊆ ℤ/4` would have length `3`) or non-simple factors (then `0 ⊆ ℤ/4`).
Catalogue: qt-def-composition-series. -/
theorem zmod4Series_jordanHolder (F : Filtration (ZMod 4) (ZMod 4))
    (hF : F.IsCompositionSeries) :
    F.toRelSeries.length = zmod4Series.toRelSeries.length ∧
      ∃ σ : Fin F.toRelSeries.length ≃ Fin zmod4Series.toRelSeries.length,
        ∀ i, Nonempty (F.Factor i ≃ₗ[ZMod 4] zmod4Series.Factor (σ i)) := by
  have hbot : ∀ N : Submodule (ZMod 4) (ZMod 4), ⊥ ⋖ N → N = two := fun N hN => by
    rcases submodule_zmod4 N with rfl | rfl | rfl
    · exact (lt_irrefl _ hN.lt).elim
    · rfl
    · exact (hN.2 (bot_lt_iff_ne_bot.mpr two_ne_bot) (lt_top_iff_ne_top.mpr two_ne_top)).elim
  have htwo : ∀ N : Submodule (ZMod 4) (ZMod 4), two ⋖ N → N = ⊤ := fun N hN => by
    rcases submodule_zmod4 N with rfl | rfl | rfl
    · exact (not_lt_bot hN.lt).elim
    · exact (lt_irrefl _ hN.lt).elim
    · rfl
  have hcov := (Filtration.isCompositionSeries_iff_covBy F).mp hF
  obtain ⟨⟨n, f, hf⟩, hh, hl⟩ := F
  have h0 : f 0 = ⊥ := hh
  have hn : f (Fin.last n) = ⊤ := hl
  have hc : ∀ i : Fin n, f i.castSucc ⋖ f i.succ := hcov
  rcases n with _ | _ | _ | n
  · exact (two_ne_bot (le_bot_iff.mp (le_top.trans (h0.symm.trans hn).ge))).elim
  · have h := hc 0
    rw [show (0 : Fin 1).castSucc = 0 from rfl, h0] at h
    exact absurd ((hbot _ h).symm.trans hn) two_ne_top
  · have h1 : f 1 = two := hbot _ (h0 ▸ hc 0)
    have hf' : f = ![⊥, two, ⊤] := funext fun i => by
      fin_cases i
      exacts [h0, h1, hn]
    subst hf'
    exact ⟨rfl, Equiv.refl _, fun i => ⟨LinearEquiv.refl _ _⟩⟩
  · have h1 : f 1 = two := hbot _ (h0 ▸ hc 0)
    have h2 : f 2 = ⊤ := htwo _ (h1 ▸ hc 1)
    exact absurd (h2 ▸ hc 2).lt not_top_lt

end ZMod4

section ZMod4Prod

open Submodule

private lemma card_prod_zmod4 (P Q : Submodule (ZMod 4) (ZMod 4)) :
    Nat.card (P.prod Q) = Nat.card P * Nat.card Q := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma card_bot_zmod4 : Nat.card (⊥ : Submodule (ZMod 4) (ZMod 4)) = 1 :=
  Nat.card_unique

/-- In a `ℤ/4`-module every maximal submodule contains all the doubles. -/
private lemma two_smul_mem_of_covBy_top {M' : Type*} [AddCommGroup M'] [Module (ZMod 4) M']
    {N : Submodule (ZMod 4) M'} (hN : N ⋖ ⊤) (y : M') : (2 : ZMod 4) • y ∈ N := by
  by_contra h
  rcases hN.eq_or_eq (le_sup_left : N ≤ N ⊔ span (ZMod 4) {(2 : ZMod 4) • y}) le_top with h1 | h1
  · exact h (h1 ▸ mem_sup_right (mem_span_singleton_self _))
  · obtain ⟨n, hn, z, hz, hnz⟩ := mem_sup.mp (h1 ▸ mem_top : y ∈ N ⊔ _)
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hz
    have key : ∀ c : ZMod 4, (1 - 2 * c) * (1 - 2 * c) = 1 := by decide
    have hy : y = (1 - 2 * c) • n := by
      rw [eq_sub_of_add_eq hnz, smul_sub, smul_smul, smul_smul, ← sub_smul]
      conv_lhs => rw [← one_smul (ZMod 4) y, ← key c]
      congr 1
      ring
    exact h (hy ▸ N.smul_mem _ (N.smul_mem _ hn))

private lemma covBy_prod_left_zmod4 {P P' : Submodule (ZMod 4) (ZMod 4)}
    (Q : Submodule (ZMod 4) (ZMod 4)) (h : P ≤ P') (hc : Nat.card P' = 2 * Nat.card P) :
    P.prod Q ⋖ P'.prod Q :=
  covBy_of_card_eq_two_mul (prod_mono h le_rfl) (by
    rw [card_prod_zmod4, card_prod_zmod4, hc, mul_assoc])

private lemma covBy_prod_right_zmod4 (P : Submodule (ZMod 4) (ZMod 4))
    {Q Q' : Submodule (ZMod 4) (ZMod 4)} (h : Q ≤ Q') (hc : Nat.card Q' = 2 * Nat.card Q) :
    P.prod Q ⋖ P.prod Q' :=
  covBy_of_card_eq_two_mul (prod_mono le_rfl h) (by
    rw [card_prod_zmod4, card_prod_zmod4, hc, mul_left_comm])

private lemma card_top_eq_two_mul_card_two :
    Nat.card (⊤ : Submodule (ZMod 4) (ZMod 4)) = 2 * Nat.card two := by
  rw [card_top_zmod4, card_two]

private lemma card_two_eq_two_mul_card_bot :
    Nat.card two = 2 * Nat.card (⊥ : Submodule (ZMod 4) (ZMod 4)) := by
  rw [card_two, card_bot_zmod4]

private lemma radicalSeries_zmod4Prod_one :
    radicalSeries (ZMod 4) (ZMod 4 × ZMod 4) 1 = two.prod two := by
  show (⊤ : Submodule (ZMod 4) (ZMod 4 × ZMod 4)) ⊓ sInf {N | N ⋖ ⊤} = two.prod two
  rw [top_inf_eq]
  refine le_antisymm ?_ (le_sInf fun N hN x hx => ?_)
  · have h1 : two.prod two ⋖ (⊤ : Submodule (ZMod 4) (ZMod 4)).prod two :=
      covBy_prod_left_zmod4 two le_top card_top_eq_two_mul_card_two
    have h2 : two.prod two ⋖ two.prod (⊤ : Submodule (ZMod 4) (ZMod 4)) :=
      covBy_prod_right_zmod4 two le_top card_top_eq_two_mul_card_two
    have h1' : (⊤ : Submodule (ZMod 4) (ZMod 4)).prod two ⋖ ⊤ := by
      rw [← prod_top]
      exact covBy_prod_right_zmod4 ⊤ le_top card_top_eq_two_mul_card_two
    have h2' : two.prod (⊤ : Submodule (ZMod 4) (ZMod 4)) ⋖ ⊤ := by
      rw [← prod_top]
      exact covBy_prod_left_zmod4 ⊤ le_top card_top_eq_two_mul_card_two
    have hs : ∀ N : Submodule (ZMod 4) (ZMod 4 × ZMod 4), N ⋖ ⊤ → sInf {N | N ⋖ ⊤} ≤ N :=
      fun N hN => sInf_le hN
    refine (le_inf (hs _ h1') (hs _ h2')).trans ?_
    rw [prod_inf_prod, top_inf_eq, inf_top_eq]
  · obtain ⟨c₁, hc₁⟩ := mem_span_singleton.mp (mem_prod.mp hx).1
    obtain ⟨c₂, hc₂⟩ := mem_span_singleton.mp (mem_prod.mp hx).2
    have : x = (2 : ZMod 4) • (c₁, c₂) := by
      ext
      · rw [← hc₁, Prod.smul_fst, smul_eq_mul, smul_eq_mul, mul_comm]
      · rw [← hc₂, Prod.smul_snd, smul_eq_mul, smul_eq_mul, mul_comm]
    exact this ▸ two_smul_mem_of_covBy_top hN _

private lemma radicalSeries_zmod4Prod_two : radicalSeries (ZMod 4) (ZMod 4 × ZMod 4) 2 = ⊥ := by
  show radicalSeries (ZMod 4) (ZMod 4 × ZMod 4) 1 ⊓
    sInf {N | N ⋖ radicalSeries (ZMod 4) (ZMod 4 × ZMod 4) 1} = ⊥
  rw [radicalSeries_zmod4Prod_one]
  have hs : ∀ N : Submodule (ZMod 4) (ZMod 4 × ZMod 4), N ⋖ two.prod two →
      sInf {N | N ⋖ two.prod two} ≤ N :=
    fun N hN => sInf_le hN
  refine le_bot_iff.mp (inf_le_right.trans ((le_inf
    (hs _ (covBy_prod_right_zmod4 two bot_le card_two_eq_two_mul_card_bot))
    (hs _ (covBy_prod_left_zmod4 two bot_le card_two_eq_two_mul_card_bot))).trans ?_))
  rw [prod_inf_prod, inf_bot_eq, bot_inf_eq, prod_bot]

private lemma radicalSeries_zmod4Prod_add_two :
    ∀ j, radicalSeries (ZMod 4) (ZMod 4 × ZMod 4) (j + 2) = ⊥
  | 0 => radicalSeries_zmod4Prod_two
  | j + 1 => le_bot_iff.mp
    ((radicalSeries_succ_le (j + 2)).trans (radicalSeries_zmod4Prod_add_two j).le)

/-- The summands of the Loewy diagram of `ℤ/4 × ℤ/4`: `ℤ/4 × 2ℤ/4` (`true`) and `2ℤ/4 × ℤ/4`
(`false`) in layer `0`, `2ℤ/4 × 0` (`true`) and `0 × 2ℤ/4` (`false`) in layer `1`. -/
private def zmod4ProdSummand : ℕ → Bool → Submodule (ZMod 4) (ZMod 4 × ZMod 4)
  | 0, true => (⊤ : Submodule (ZMod 4) (ZMod 4)).prod two
  | 0, false => two.prod ⊤
  | 1, true => two.prod ⊥
  | 1, false => (⊥ : Submodule (ZMod 4) (ZMod 4)).prod two
  | _ + 2, _ => ⊥

private lemma zmod4ProdSummand_covBy :
    ∀ j, j < 2 → ∀ x, radicalSeries (ZMod 4) (ZMod 4 × ZMod 4) (j + 1) ⋖ zmod4ProdSummand j x
  | 0, _, true => radicalSeries_zmod4Prod_one ▸
    covBy_prod_left_zmod4 two le_top card_top_eq_two_mul_card_two
  | 0, _, false => radicalSeries_zmod4Prod_one ▸
    covBy_prod_right_zmod4 two le_top card_top_eq_two_mul_card_two
  | 1, _, true => by
    rw [radicalSeries_zmod4Prod_two, ← prod_bot]
    exact covBy_prod_left_zmod4 ⊥ bot_le card_two_eq_two_mul_card_bot
  | 1, _, false => by
    rw [radicalSeries_zmod4Prod_two, ← prod_bot]
    exact covBy_prod_right_zmod4 ⊥ bot_le card_two_eq_two_mul_card_bot

/-- The two summands of a layer together span it. -/
private lemma zmod4ProdSummand_sup : ∀ j, j < 2 →
    zmod4ProdSummand j true ⊔ zmod4ProdSummand j false = radicalSeries (ZMod 4) (ZMod 4 × ZMod 4) j
  | 0, _ => by
    show (⊤ : Submodule (ZMod 4) (ZMod 4)).prod two ⊔ two.prod ⊤ = ⊤
    rw [prod_sup_prod, top_sup_eq, sup_top_eq, prod_top]
  | 1, _ => by
    show two.prod ⊥ ⊔ (⊥ : Submodule (ZMod 4) (ZMod 4)).prod two = _
    rw [prod_sup_prod, sup_bot_eq, bot_sup_eq, radicalSeries_zmod4Prod_one]

/-- The two summands of a layer meet in the next layer. -/
private lemma zmod4ProdSummand_inf : ∀ j, j < 2 → ∀ x,
    zmod4ProdSummand j x ⊓ zmod4ProdSummand j (!x) =
      radicalSeries (ZMod 4) (ZMod 4 × ZMod 4) (j + 1)
  | 0, _, true => by
    show (⊤ : Submodule (ZMod 4) (ZMod 4)).prod two ⊓ two.prod ⊤ = _
    rw [prod_inf_prod, top_inf_eq, inf_top_eq, radicalSeries_zmod4Prod_one]
  | 0, _, false => by
    show two.prod (⊤ : Submodule (ZMod 4) (ZMod 4)) ⊓ (⊤ : Submodule (ZMod 4) (ZMod 4)).prod two = _
    rw [prod_inf_prod, top_inf_eq, inf_top_eq, radicalSeries_zmod4Prod_one]
  | 1, _, true => by
    show two.prod ⊥ ⊓ (⊥ : Submodule (ZMod 4) (ZMod 4)).prod two = _
    rw [prod_inf_prod, inf_bot_eq, bot_inf_eq, prod_bot, radicalSeries_zmod4Prod_two]
  | 1, _, false => by
    show (⊥ : Submodule (ZMod 4) (ZMod 4)).prod two ⊓ two.prod ⊥ = _
    rw [prod_inf_prod, inf_bot_eq, bot_inf_eq, prod_bot, radicalSeries_zmod4Prod_two]

/-- The Loewy diagram of `ℤ/4 × ℤ/4` over `ℤ/4`: layer `0` has the nodes `a₁ = ℤ/4 × 2ℤ/4` and
`a₂ = 2ℤ/4 × ℤ/4` over `rad¹ = 2ℤ/4 × 2ℤ/4`, and layer `1` the nodes `b₁ = 2ℤ/4 × 0` and
`b₂ = 0 × 2ℤ/4` over `rad² = 0`. -/
def zmod4ProdDiagram : LoewyDiagram (ZMod 4) (ZMod 4 × ZMod 4) where
  Node j := {_x : Bool // j < 2}
  submodule {j} a := zmod4ProdSummand j a.1
  covBy_submodule := fun {j} a => zmod4ProdSummand_covBy j a.2 a.1
  sup_submodule := by
    intro j
    rcases Nat.lt_or_ge j 2 with hj | hj
    · refine le_antisymm (sup_le (radicalSeries_succ_le j) (iSup_le fun a => ?_)) ?_
      · rw [← zmod4ProdSummand_sup j hj]
        cases a.1
        · exact le_sup_right
        · exact le_sup_left
      · rw [← zmod4ProdSummand_sup j hj]
        exact le_sup_of_le_right (sup_le (le_iSup_of_le ⟨true, hj⟩ le_rfl)
          (le_iSup_of_le ⟨false, hj⟩ le_rfl))
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      rw [radicalSeries_zmod4Prod_add_two (k + 1), radicalSeries_zmod4Prod_add_two k]
      exact le_bot_iff.mp (sup_le le_rfl (iSup_le fun a => absurd a.2 (by omega)))
  inf_submodule := by
    rintro j ⟨x, hj⟩
    have hne : ∀ b : {_x : Bool // j < 2}, b ≠ ⟨x, hj⟩ → b.1 = !x := by
      rintro ⟨y, _⟩ hb
      cases x <;> cases y <;> first | rfl | exact absurd rfl hb
    refine le_antisymm (le_trans (inf_le_inf_left _ (sup_le (zmod4ProdSummand_covBy j hj (!x)).le
      (iSup₂_le fun b hb => ?_))) (zmod4ProdSummand_inf j hj x).le)
      (le_inf (zmod4ProdSummand_covBy j hj x).le le_sup_left)
    show zmod4ProdSummand j b.1 ≤ _
    rw [hne b hb]
  exhaustive := ⟨2, radicalSeries_zmod4Prod_two⟩

/-- In the Loewy diagram of `ℤ/4 × ℤ/4` the complement of a layer-`1` node is the other node. -/
private lemma zmod4ProdDiagram_complement (x : Bool) (hx : 1 < 2) :
    zmod4ProdDiagram.complement (j := 1) ⟨x, hx⟩ = zmod4ProdSummand 1 (!x) := by
  refine le_antisymm (sup_le (radicalSeries_zmod4Prod_two.le.trans bot_le)
    (iSup₂_le fun ⟨y, _⟩ hb => ?_)) (le_sup_of_le_right (le_iSup₂_of_le ⟨!x, hx⟩
      (fun h => by cases x <;> cases congrArg Subtype.val h) le_rfl))
  show zmod4ProdSummand 1 y ≤ _
  cases x <;> cases y <;> first | exact le_rfl | exact absurd rfl hb

/-- A layer of two nodes, with one non-split and one split extension. In the Loewy diagram of
`ℤ/4 × ℤ/4` over `ℤ/4` there is an arrow from `a₁ = ℤ/4 × 2ℤ/4` (layer `0`) to
`b₁ = 2ℤ/4 × 0` (layer `1`), since `ℤ/4 × 2ℤ/4 / 0 × 2ℤ/4 ≅ ℤ/4` does not split. There is no
arrow from `a₁` to `b₂ = 0 × 2ℤ/4`, since `ℤ/4 × 2ℤ/4 / 2ℤ/4 × 0 ≅ ℤ/2 × ℤ/2` splits by
`ℤ/4 × 0`. -/
theorem LoewyDiagram.zmod4Prod_arrow :
    zmod4ProdDiagram.Arrow (j := 0) ⟨true, by decide⟩ ⟨true, by decide⟩ ∧
      ¬ zmod4ProdDiagram.Arrow (j := 0) ⟨true, by decide⟩ ⟨false, by decide⟩ := by
  refine ⟨?_, fun h => h ⟨(⊤ : Submodule (ZMod 4) (ZMod 4)).prod ⊥, ?_, ?_⟩⟩
  · rintro ⟨N, h1, h2⟩
    rw [zmod4ProdDiagram_complement, radicalSeries_zmod4Prod_one] at h1
    rw [radicalSeries_zmod4Prod_one] at h2
    have hx : ((1 : ZMod 4), (0 : ZMod 4)) ∈ N ⊔ two.prod two := by
      rw [h2]
      exact mem_prod.mpr ⟨mem_top, zero_mem _⟩
    obtain ⟨n, hn, z, hz, hnz⟩ := mem_sup.mp hx
    have h2z : (2 : ZMod 4) • z = 0 := by
      obtain ⟨hz1, hz2⟩ := mem_prod.mp hz
      rw [mem_two_iff] at hz1 hz2
      ext
      · rcases hz1 with h | h <;>
          simp only [Prod.smul_fst, smul_eq_mul, h, Prod.fst_zero] <;> decide
      · rcases hz2 with h | h <;>
          simp only [Prod.smul_snd, smul_eq_mul, h, Prod.snd_zero] <;> decide
    have h2n : (2 : ZMod 4) • n = ((2 : ZMod 4), (0 : ZMod 4)) := by
      rw [eq_sub_of_add_eq hnz, smul_sub, h2z, sub_zero, Prod.smul_mk, smul_eq_mul, smul_zero,
        mul_one]
    have hmem : ((2 : ZMod 4), (0 : ZMod 4)) ∈ N ⊓ two.prod two :=
      ⟨h2n ▸ N.smul_mem 2 hn, mem_prod.mpr ⟨(mem_two_iff 2).mpr (Or.inr rfl), zero_mem _⟩⟩
    rw [h1] at hmem
    exact absurd (mem_prod.mp hmem).1 (by rw [mem_bot]; decide)
  · rw [zmod4ProdDiagram_complement, radicalSeries_zmod4Prod_one]
    show (⊤ : Submodule (ZMod 4) (ZMod 4)).prod ⊥ ⊓ two.prod two = two.prod ⊥
    rw [prod_inf_prod, top_inf_eq, bot_inf_eq]
  · rw [radicalSeries_zmod4Prod_one]
    show (⊤ : Submodule (ZMod 4) (ZMod 4)).prod ⊥ ⊔ two.prod two = (⊤ : Submodule _ _).prod two
    rw [prod_sup_prod, top_sup_eq, bot_sup_eq]

end ZMod4Prod

/-- The Loewy diagram of `ℤ/4` over itself, one node `ℤ/2` (head) in layer `0` with an arrow to
one node `ℤ/2` (socle) in layer `1`. It is defined as `zmod4Diagram` (`zmod4DiagramModel_eq`),
and has the shape of the source's middle diagram `Ln,p → Ln,p′` of a reducible standard module.

See more: Ridout–Saint-Aubin, *Standard modules, induction and the structure of the Temperley–Lieb
algebra*, §9, unnumbered, p. 43, where Loewy diagrams are introduced. The source's first claim,
that the diagram of an irreducible module is a single node with no arrows, is proved for this
example as `zmod4DiagramModel_factor_single_node`; that this diagram is not a single node is
`zmod4DiagramModel_not_single_node`. -/
def zmod4DiagramModel : LoewyDiagram (ZMod 4) (ZMod 4) := zmod4Diagram

/-- `zmod4DiagramModel` is `zmod4Diagram`. -/
theorem zmod4DiagramModel_eq : zmod4DiagramModel = zmod4Diagram := rfl

/-- The source's first claim at the witness: each node of the Loewy diagram of `ℤ/4` presents an
irreducible module (`ℤ/2`), and every Loewy diagram of that module is a single node, in layer `0`,
with no arrows. Would fail if nodes could present non-simple modules (the node `ℤ/4` of a diagram
whose layers were not split off by the radical), or if arrows could join nodes of one module's
single layer. Catalogue: qt-def-loewy-diagram. -/
theorem zmod4DiagramModel_factor_single_node {j : ℕ} (a : zmod4DiagramModel.Node j)
    (D : LoewyDiagram (ZMod 4) (zmod4DiagramModel.Factor a)) :
    Nonempty (D.Node 0) ∧ Subsingleton (D.Node 0) ∧ (∀ k, IsEmpty (D.Node (k + 1))) ∧
      ∀ k (b : D.Node k) (c : D.Node (k + 1)), ¬ D.Arrow b c := by
  have := LoewyDiagram.isSimpleModule_factor zmod4DiagramModel a
  exact LoewyDiagram.single_node_of_isSimpleModule D

/-- Separation at the witness: the Loewy diagram of `ℤ/4` is not a single node (it has a node in
layer `1`, and an arrow from layer `0` to it), so `ℤ/4` is not irreducible. Would fail if the
radical series stopped after one step (all of `ℤ/4` in layer `0`), or if arrows recorded split
extensions. Catalogue: qt-def-loewy-diagram. -/
theorem zmod4DiagramModel_not_single_node :
    Nonempty (zmod4DiagramModel.Node 1) ∧
      (∃ (a : zmod4DiagramModel.Node 0) (b : zmod4DiagramModel.Node 1),
        zmod4DiagramModel.Arrow a b) ∧ ¬ IsSimpleModule (ZMod 4) (ZMod 4) := by
  refine ⟨⟨⟨(), by decide⟩⟩, LoewyDiagram.zmod4_arrow, fun h => ?_⟩
  exact ((LoewyDiagram.single_node_of_isSimpleModule zmod4Diagram).2.2.1 0).false ⟨(), by decide⟩

/-- On a concrete simple module, every Loewy diagram of the field `ℤ/2` over itself
has at most one node in layer `0`. Would fail if the summands of a layer were not required to be
independent (the same summand could then be listed twice).
Catalogue: qt-def-loewy-diagram. -/
theorem LoewyDiagram.zmod2_subsingleton_node_zero :
    ∀ D : LoewyDiagram (ZMod 2) (ZMod 2), Subsingleton (D.Node 0) :=
  fun D => (single_node_of_isSimpleModule D).2.1

/-- `ℤ/4` over itself has a Loewy diagram with an arrow from layer `0` to layer `1`. Would fail if
an arrow recorded a split extension instead of a non-split one.
Catalogue: qt-def-loewy-diagram. -/
theorem LoewyDiagram.zmod4_exists_arrow :
    ∃ (D : LoewyDiagram (ZMod 4) (ZMod 4)) (a : D.Node 0) (b : D.Node 1), D.Arrow a b := by
  obtain ⟨a, b, h⟩ := zmod4_arrow
  exact ⟨zmod4Diagram, a, b, h⟩

end Module
