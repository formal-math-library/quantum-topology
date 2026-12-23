import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Evaluating beads along the cycles of a permutation

A functional gives a number to beads on strands that close up by a permutation: the product over
the cycles of its value on the product of the beads, later strands to the left. For a cyclic
functional any list of the cycles gives this number.

## Main definitions

* `Canon.BraidBeads.IsCycleList`: a list of the cycles of a permutation.
* `Canon.BraidBeads.cycleTrace`: the evaluation.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BraidBeads

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
  {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The lists in `C` run along the cycles of `σ`, each cycle once. -/
structure IsCycleList (σ : Equiv.Perm ι) (C : List (List ι)) : Prop where
  nodup : C.flatten.Nodup
  mem : ∀ p, p ∈ C.flatten
  ne_nil : ∀ l ∈ C, l ≠ []
  map_eq : ∀ l ∈ C, l.map σ = l.rotate 1

/-- The product of the values along one list, later entries to the left. -/
def listWord (l : List ι) (f : ι → H) : H := (l.map f).reverse.prod

omit [DecidableEq ι] in
@[simp] theorem listWord_nil (f : ι → H) : listWord ([] : List ι) f = 1 := rfl

omit [DecidableEq ι] in
theorem listWord_cons (p : ι) (l : List ι) (f : ι → H) :
    listWord (p :: l) f = listWord l f * f p := by simp [listWord]

omit [DecidableEq ι] in
theorem listWord_append (l l' : List ι) (f : ι → H) :
    listWord (l ++ l') f = listWord l' f * listWord l f := by simp [listWord]

omit [DecidableEq ι] in
theorem listWord_congr {l : List ι} {f g : ι → H} (h : ∀ p ∈ l, f p = g p) :
    listWord l f = listWord l g := by
  simp only [listWord, List.map_congr_left h]

/-- The product over a list of lists of the values of `μ` along them. -/
def listsValue (μ : H →ₗ[k] k) (C : List (List ι)) (f : ι → H) : k :=
  (C.map fun l => μ (listWord l f)).prod

omit [DecidableEq ι] in
@[simp] theorem listsValue_nil (μ : H →ₗ[k] k) (f : ι → H) :
    listsValue μ ([] : List (List ι)) f = 1 := rfl

omit [DecidableEq ι] in
@[simp] theorem listsValue_cons (μ : H →ₗ[k] k) (l : List ι) (C : List (List ι)) (f : ι → H) :
    listsValue μ (l :: C) f = μ (listWord l f) * listsValue μ C f := by simp [listsValue]

omit [DecidableEq ι] in
theorem listsValue_congr {μ : H →ₗ[k] k} {C : List (List ι)} {f g : ι → H}
    (h : ∀ p ∈ C.flatten, f p = g p) : listsValue μ C f = listsValue μ C g :=
  congrArg List.prod (List.map_congr_left fun l hl => congrArg μ
    (listWord_congr fun p hp => h p (List.mem_flatten.2 ⟨l, hl, hp⟩)))

/-- In a list without repetition the product is linear in each entry. -/
theorem listWord_linear : ∀ {l : List ι}, l.Nodup → ∀ {p : ι}, p ∈ l → ∀ f : ι → H,
    ∃ a b : H, ∀ x, listWord l (update f p x) = a * x * b
  | q :: l, hl, p, hp, f => by
    obtain ⟨hq, hl⟩ := List.nodup_cons.1 hl
    rcases List.mem_cons.1 hp with rfl | hp
    · refine ⟨listWord l f, 1, fun x => ?_⟩
      rw [listWord_cons, update_self, mul_one,
        listWord_congr (g := f) fun r hr => update_of_ne (ne_of_mem_of_not_mem hr hq) _ _]
    · obtain ⟨a, b, h⟩ := listWord_linear hl hp f
      refine ⟨a, b * f q, fun x => ?_⟩
      rw [listWord_cons, h, update_of_ne (ne_of_mem_of_not_mem hp hq).symm, mul_assoc]

/-- In a list of lists without repetition the value is linear in each entry. -/
theorem listsValue_linear (μ : H →ₗ[k] k) : ∀ {C : List (List ι)}, C.flatten.Nodup → ∀ {p : ι},
    p ∈ C.flatten → ∀ f : ι → H,
    ∃ g : H →ₗ[k] k, ∀ x, listsValue μ C (update f p x) = g x
  | l :: C, hC, p, hp, f => by
    obtain ⟨hl, hC, hd⟩ := List.nodup_append.1 (List.flatten_cons ▸ hC)
    rcases List.mem_append.1 (List.flatten_cons ▸ hp) with hp | hp
    · obtain ⟨a, b, h⟩ := listWord_linear hl hp f
      refine ⟨(listsValue μ C f) • (μ ∘ₗ LinearMap.mulRight k b ∘ₗ LinearMap.mulLeft k a),
        fun x => ?_⟩
      rw [listsValue_cons, h, listsValue_congr (g := f) fun r hr =>
        update_of_ne (fun e => hd p hp r hr e.symm) _ _]
      simp [mul_comm]
    · obtain ⟨g, hg⟩ := listsValue_linear μ hC hp f
      refine ⟨μ (listWord l f) • g, fun x => ?_⟩
      rw [listsValue_cons, hg, listWord_congr (g := f) fun r hr =>
        update_of_ne (hd r hr p hp) _ _]
      rfl

/-- The values along lists covering every strand once, as a multilinear map. -/
def listsMultilinear (μ : H →ₗ[k] k) (C : List (List ι)) (hn : C.flatten.Nodup)
    (hm : ∀ p, p ∈ C.flatten) : MultilinearMap k (fun _ : ι => H) k :=
  MultilinearMap.mk' (listsValue μ C)
    (fun f p x y => by
      obtain ⟨g, hg⟩ := listsValue_linear μ hn (hm p) f
      simp [hg])
    fun f p c x => by
      obtain ⟨g, hg⟩ := listsValue_linear μ hn (hm p) f
      simp [hg]

section Orbits

variable [Fintype ι]

/-- The cycle through a point, from that point on. -/
def orbitList (σ : Equiv.Perm ι) (p : ι) : List ι :=
  (List.range (minimalPeriod σ p)).map fun i => σ^[i] p

omit [DecidableEq ι] in
theorem minimalPeriod_pos (σ : Equiv.Perm ι) (p : ι) : 0 < minimalPeriod σ p :=
  minimalPeriod_pos_of_mem_periodicPts ⟨orderOf σ, orderOf_pos σ, by
    show σ^[orderOf σ] p = p
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩

omit [DecidableEq ι] in
theorem mem_orbitList {σ : Equiv.Perm ι} {p q : ι} : q ∈ orbitList σ p ↔ σ.SameCycle p q := by
  simp only [orbitList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    exact ⟨i % minimalPeriod σ p, Nat.mod_lt _ (minimalPeriod_pos σ p), by
      rw [iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]; exact hi⟩

omit [DecidableEq ι] in
theorem orbitList_map (σ : Equiv.Perm ι) (p : ι) :
    (orbitList σ p).map σ = (orbitList σ p).rotate 1 := by
  have hL := minimalPeriod_pos σ p
  refine List.ext_getElem (by simp [orbitList]) fun i hi _ => ?_
  simp only [orbitList, List.length_map, List.length_range] at hi
  simp only [orbitList, List.getElem_map, List.getElem_range, List.getElem_rotate,
    List.length_map, List.length_range, iterate_mod_minimalPeriod_eq]
  rw [← Function.iterate_succ_apply' σ i p]

omit [DecidableEq ι] [Fintype ι] in
theorem nodup_orbitList (σ : Equiv.Perm ι) (p : ι) : (orbitList σ p).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ h
  simp only [orbitList, List.length_map, List.length_range] at hi hj
  simp only [orbitList, List.getElem_map, List.getElem_range] at h
  exact Fin.ext (iterate_injOn_Iio_minimalPeriod hi hj h)

/-- The cycles of a permutation. -/
def cycleList (σ : Equiv.Perm ι) : List (List ι) :=
  haveI : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid σ))).toList.map
    fun q => orbitList σ q.out

omit [DecidableEq ι] in
theorem isCycleList_cycleList (σ : Equiv.Perm ι) : IsCycleList σ (cycleList σ) where
  nodup := by
    refine List.nodup_flatten.2 ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
      exact nodup_orbitList σ _
    · refine List.pairwise_map.2 ((Finset.nodup_toList _).imp fun {q q'} hne r hr hr' => hne ?_)
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound ((mem_orbitList.1 hr).trans (mem_orbitList.1 hr').symm)
  mem p := by
    refine List.mem_flatten.2 ⟨orbitList σ
      (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) p).out, List.mem_map.2 ⟨_, by simp, rfl⟩, ?_⟩
    exact mem_orbitList.2 (Quotient.exact (Quotient.out_eq
        (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) p)))
  ne_nil l hl := by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
    intro e
    have := (mem_orbitList (σ := σ)).2 (Equiv.Perm.SameCycle.refl σ q.out)
    simp [e] at this
  map_eq l hl := by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
    exact orbitList_map σ _

/-- The product over the cycles of `σ` of the values of `μ` on the products of the beads along
them. -/
def cycleTrace (μ : H →ₗ[k] k) (σ : Equiv.Perm ι) : (⨂[k] _ : ι, H) →ₗ[k] k :=
  PiTensorProduct.lift (listsMultilinear μ (cycleList σ) (isCycleList_cycleList σ).nodup
    (isCycleList_cycleList σ).mem)

theorem cycleTrace_tprod (μ : H →ₗ[k] k) (σ : Equiv.Perm ι) (f : ι → H) :
    cycleTrace μ σ (PiTensorProduct.tprod k f) = listsValue μ (cycleList σ) f := by
  simp [cycleTrace, listsMultilinear]

omit [DecidableEq ι] in
/-- A cycle of a list of cycles is the cycle through each of its points, rotated. -/
theorem IsCycleList.isRotated {σ : Equiv.Perm ι} {C : List (List ι)} (h : IsCycleList σ C)
    {l : List ι} (hl : l ∈ C) {p : ι} (hp : p ∈ l) : l ~r orbitList σ p := by
  have hn : l.Nodup := (List.nodup_flatten.1 h.nodup).1 l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  refine ⟨i, ?_⟩
  have hstep : ∀ (j : ℕ), (σ^[j]) l[i] = l[(i + j) % l.length]'(Nat.mod_lt _ (by omega)) := by
    intro j
    induction j with
    | zero => simp [Nat.mod_eq_of_lt hi]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      have hget : ∀ (m : ℕ) (hm : m < l.length),
          σ l[m] = l[(m + 1) % l.length]'(Nat.mod_lt _ (by omega)) := fun m hm => by
        have := (List.getElem_map (l := l) σ (i := m) (h := by simpa using hm)).symm
        rw [this]
        simp only [h.map_eq l hl, List.getElem_rotate]
      rw [hget]
      congr 1
      rw [Nat.mod_add_mod]
      rfl
  have hper : minimalPeriod σ l[i] = l.length := by
    refine le_antisymm (IsPeriodicPt.minimalPeriod_le (by omega) ?_) ?_
    · show (σ^[l.length]) l[i] = l[i]
      simp [hstep, Nat.mod_eq_of_lt hi]
    · by_contra hlt
      push Not at hlt
      have hL := minimalPeriod_pos σ l[i]
      have e := (hstep (minimalPeriod σ l[i])).symm.trans
        (iterate_minimalPeriod (f := (σ : ι → ι)) (x := l[i]))
      have := hn.getElem_inj_iff.1 e
      rcases Nat.lt_or_ge (i + minimalPeriod σ l[i]) l.length with hc | hc
      · rw [Nat.mod_eq_of_lt hc] at this; omega
      · rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)] at this; omega
  refine List.ext_getElem (by simp [orbitList, hper]) fun j hj _ => ?_
  simp [orbitList, hstep, add_comm]

omit [DecidableEq ι] [Fintype ι] in
theorem listWord_rotated {μ : H →ₗ[k] k} (hμ : ∀ x y, μ (x * y) = μ (y * x)) {l l' : List ι}
    (h : l ~r l') (f : ι → H) : μ (listWord l f) = μ (listWord l' f) := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, listWord_append, hμ, ← listWord_append,
    List.take_append_drop]

/-- For a cyclic functional every list of the cycles gives the evaluation. -/
theorem IsCycleList.cycleTrace_eq {μ : H →ₗ[k] k} (hμ : ∀ x y, μ (x * y) = μ (y * x))
    {σ : Equiv.Perm ι} {C : List (List ι)} (h : IsCycleList σ C) (f : ι → H) :
    cycleTrace μ σ (PiTensorProduct.tprod k f) = listsValue μ C f := by
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  let F : Quotient (Equiv.Perm.SameCycle.setoid σ) → k := fun q =>
      μ (listWord (orbitList σ q.out) f)
  have key : ∀ {D : List (List ι)}, IsCycleList σ D → listsValue μ D f = ∏ q, F q := by
    classical
    intro D hD
    rcases isEmpty_or_nonempty ι with hι | hι
    · obtain rfl : D = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
        hD.ne_nil l hl (List.eq_nil_iff_forall_not_mem.2 fun p => isEmptyElim p)
      simp
    let g : List ι → Quotient (Equiv.Perm.SameCycle.setoid σ) :=
      fun l => Quotient.mk _ (l.head?.getD (Classical.arbitrary ι))
    have hg : ∀ l ∈ D, ∀ p ∈ l, g l = Quotient.mk _ p := fun l hl p hp => by
      obtain ⟨q, l', rfl⟩ := List.exists_cons_of_ne_nil (hD.ne_nil l hl)
      exact Quotient.sound (mem_orbitList.1 ((hD.isRotated hl hp).mem_iff.1 (by simp))).symm
    have hterm : ∀ l ∈ D, μ (listWord l f) = F (g l) := fun l hl => by
      obtain ⟨q, l', rfl⟩ := List.exists_cons_of_ne_nil (hD.ne_nil l hl)
      have hq : σ.SameCycle q (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) q).out :=
        (Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) q))).symm
      have hm : (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) q).out ∈ q :: l' :=
        (hD.isRotated hl List.mem_cons_self).mem_iff.2 (mem_orbitList.2 hq)
      exact listWord_rotated hμ (hD.isRotated hl hm) f
    have hnd : (D.map g).Nodup := by
      refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ (List.nodup_flatten.1 hD.nodup).2)
      intro l l' hl hl' hd e
      obtain ⟨q, m, rfl⟩ := List.exists_cons_of_ne_nil (hD.ne_nil l hl)
      obtain ⟨q', m', rfl⟩ := List.exists_cons_of_ne_nil (hD.ne_nil l' hl')
      rw [hg _ hl q List.mem_cons_self, hg _ hl' q' List.mem_cons_self] at e
      exact hd List.mem_cons_self
        ((hD.isRotated hl' List.mem_cons_self).mem_iff.2 (mem_orbitList.2 (Quotient.exact e).symm))
    have huniv : (D.map g).toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun q => by
      obtain ⟨l, hl, hq⟩ := List.mem_flatten.1 (hD.mem q.out)
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, (hg l hl _ hq).trans (Quotient.out_eq q)⟩)
    rw [listsValue, List.map_congr_left hterm, ← huniv, List.prod_toFinset _ hnd, List.map_map]
    rfl
  rw [cycleTrace_tprod, key (isCycleList_cycleList σ), key h]

end Orbits

omit [DecidableEq ι] [DecidableEq κ] in
/-- Renamed cycles are the cycles of the renamed permutation. -/
theorem IsCycleList.rename {σ : Equiv.Perm ι} {C : List (List ι)} (h : IsCycleList σ C)
    (e : ι ≃ κ) : IsCycleList (e.permCongr σ) (C.map (List.map e)) where
  nodup := by rw [← List.map_flatten]; exact h.nodup.map e.injective
  mem p := by
    rw [← List.map_flatten]
    exact List.mem_map.2 ⟨e.symm p, h.mem _, e.apply_symm_apply p⟩
  ne_nil l hl := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    simp [h.ne_nil m hm]
  map_eq l hl := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    rw [List.map_map, ← List.map_rotate, ← h.map_eq m hm, List.map_map]
    exact List.map_congr_left fun p _ => by simp [Equiv.permCongr_apply]

/-- The evaluation does not depend on the names of the strands. -/
theorem cycleTrace_rename [Fintype ι] [Fintype κ] {μ : H →ₗ[k] k}
    (hμ : ∀ x y, μ (x * y) = μ (y * x)) (σ : Equiv.Perm ι) (e : ι ≃ κ) (x : ⨂[k] _ : ι, H) :
    cycleTrace μ (e.permCongr σ) (BraidBeads.rename e x) = cycleTrace μ σ x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, map_smul, map_smul, rename_tprod,
      ((isCycleList_cycleList σ).rename e).cycleTrace_eq hμ, cycleTrace_tprod]
    congr 1
    simp only [listsValue, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
    simp only [listWord, Function.comp_apply]
    rw [List.map_map]
    exact congrArg (fun m => μ (List.prod (List.reverse m)))
      (List.map_congr_left fun q _ => congrArg f (e.symm_apply_apply q))
  | add x y hx hy => simp [hx, hy]

/-- Beads at the bottom of a word go round to its top. -/
theorem cycleTrace_mul_comm [Fintype ι] {μ : H →ₗ[k] k} (hμ : ∀ x y, μ (x * y) = μ (y * x))
    (σ : Equiv.Perm ι) (x y : ⨂[k] _ : ι, H) :
    cycleTrace μ σ (x * y) = cycleTrace μ σ (BraidBeads.rename σ.symm y * x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r' g =>
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, rename_tprod, Equiv.symm_symm,
        PiTensorProduct.tprod_mul_tprod, cycleTrace_tprod]
      rw [smul_comm]
      congr 2
      refine congrArg List.prod (List.map_congr_left fun l hl => ?_)
      obtain ⟨p, l', rfl⟩ := List.exists_cons_of_ne_nil ((isCycleList_cycleList σ).ne_nil l hl)
      have hrot := (isCycleList_cycleList σ).map_eq _ hl
      rw [List.rotate_cons_succ, List.rotate_zero] at hrot
      have key : ∀ (q : ι) (m : List ι), (q :: m).map σ = m ++ [p] →
          ∃ Z, listWord (q :: m) ((g ∘ σ) * f) = g p * Z ∧
            listWord (q :: m) (f * g) = Z * g q := by
        intro q m
        induction m generalizing q with
        | nil =>
          intro hm
          simp only [List.map_cons, List.map_nil, List.nil_append, List.cons.injEq, and_true] at hm
          exact ⟨f q, by simp [listWord, hm], by simp [listWord]⟩
        | cons r m ih =>
          intro hm
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at hm
          obtain ⟨Z, h₁, h₂⟩ := ih r (by simpa using hm.2)
          refine ⟨Z * g r * f q, ?_, ?_⟩
          · rw [listWord_cons, h₁]
            simp [hm.1, mul_assoc]
          · rw [listWord_cons, h₂]
            simp [mul_assoc]
      obtain ⟨Z, h₁, h₂⟩ := key p l' hrot
      rw [h₁, h₂, hμ]
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, add_mul, map_add]
  | add x z hx hz => simp [mul_add, add_mul, hx, hz]

end Canon.BraidBeads

end
