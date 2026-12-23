import Canon.Topology.Knot.FiniteType.ChordDiagram.Dashed
import Mathlib.Algebra.Ring.Int.Field


noncomputable section

open JacobiDiagram (HalfEdge)

namespace WideningPairingRelation

open JacobiDiagram CircledJacobiSpace

def emptyDiagram (X : TangleSkeleton) (Y : Type*) : JacobiDiagram X Y where
  ends := ∅
  pair := id
  pair_pair _ := rfl
  pair_eq_self _ := by simp
  inner_mem _ _ _ h := by simp at h

def legEquiv {X : TangleSkeleton} {Y Y' : Type*} (τ : Y ≃ Y') : HalfEdge X Y ≃ HalfEdge X Y' where
  toFun | .inner v k => .inner v k | .leg y n => .leg (τ y) n | .foot j t => .foot j t
  invFun | .inner v k => .inner v k | .leg y n => .leg (τ.symm y) n | .foot j t => .foot j t
  left_inv := by rintro (_ | _ | _) <;> simp only [Equiv.symm_apply_apply]
  right_inv := by rintro (_ | _ | _) <;> simp only [Equiv.apply_symm_apply]

def relabelLegs {X : TangleSkeleton} {Y Y' : Type*} (τ : Y ≃ Y') (D : JacobiDiagram X Y) :
    JacobiDiagram X Y' where
  ends := D.ends.map (legEquiv τ).toEmbedding
  pair e := legEquiv τ (D.pair ((legEquiv τ).symm e))
  pair_pair e := by
    simp only [Equiv.symm_apply_apply, D.pair_pair, Equiv.apply_symm_apply]
  pair_eq_self e := by rw [← Equiv.eq_symm_apply, D.pair_eq_self, Finset.mem_map_equiv]
  inner_mem v k k' h := Finset.mem_map_equiv.2 (D.inner_mem v k k' (Finset.mem_map_equiv.1 h))

variable (R : Type*) [CommRing R]

theorem diagram_mem_pairingRelation_zero {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    (c : ℕ) : diagram R D c ∈ pairingRelation R X Y 0 := by
  have hcard : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * 0)) =>
      ∀ i, π (π i) = i ∧ π i ≠ i).card = 1 := by decide
  have hν : ∀ e : HalfEdge X Y, HalfEdge.mapLabel (Sum.inl (β := Fin (2 * 0))) e =
      legEquiv (Equiv.sumEmpty Y (Fin 0)).symm e := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> rfl
  have hj : ∀ (π : Equiv.Perm (Fin (2 * 0))) (h : HalfEdge X (Y ⊕ Fin (2 * 0))),
      legJoin π h = h := by
    intro π h
    rcases h with ⟨v, k⟩ | ⟨y | i, _ | n⟩ | ⟨j, t⟩ <;> first | rfl | exact i.elim0
  refine Submodule.subset_span ⟨relabelLegs (Equiv.sumEmpty Y (Fin 0)).symm D, fun _ => D,
    fun _ => 0, c, fun i => i.elim0, fun π _ => ?_, ?_⟩
  · refine ⟨fun a b hab => ?_, fun h => by rw [hj, hj], fun h hh => absurd (hj π h) hh,
      fun h _ _ => ⟨(legEquiv (Equiv.sumEmpty Y (Fin 0)).symm).symm h, ?_⟩,
      fun e => ?_, fun e _ => ⟨0, ?_⟩, ?_⟩
    · rw [hν, hν] at hab
      exact (legEquiv _).injective hab
    · rw [hν, Equiv.apply_symm_apply]
    · rw [hj, hν]
      simp [relabelLegs, D.pair_eq_self]
    · show (relabelLegs _ D).pair (HalfEdge.mapLabel Sum.inl e) =
        HalfEdge.mapLabel Sum.inl (D.pair e)
      rw [hν, hν]
      simp [relabelLegs]
    · rw [eq_comm, Nat.card_eq_zero]
      exact Or.inl ⟨fun q => Quot.ind (β := fun _ => False) (fun a => a.2.1 (hj π a.1)) q⟩
  · rw [Finset.sum_const, hcard, one_smul, zero_add]

theorem pairingRelation_zero_eq_top {X : TangleSkeleton} {Y : Type*} :
    pairingRelation R X Y 0 = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Submodule.Quotient.induction_on with | H f => ?_
  induction f using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ hf hg
  | single p r =>
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ r (diagram_mem_pairingRelation_zero R p.1 p.2)

theorem ends_eq_empty_iff {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    D.ends = ∅ ↔ ∀ e, D.pair e = e := by
  simp only [Finset.eq_empty_iff_forall_notMem, D.pair_eq_self]

theorem ends_eq_empty_iff_of_isRelabel {X : TangleSkeleton} {Y : Type*} {σ : Equiv.Perm _}
    {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D') : D.ends = ∅ ↔ D'.ends = ∅ := by
  rw [ends_eq_empty_iff, ends_eq_empty_iff]
  refine ⟨fun hD e => ?_, fun hD' e => σ.injective ?_⟩
  · rw [← σ.apply_symm_apply e, h, hD]
  · rw [← h, hD']

theorem ends_ne_empty_of_pair_ne {X : TangleSkeleton} {Y : Type*} {D : JacobiDiagram X Y}
    {e : HalfEdge X Y} (h : D.pair e ≠ e) : D.ends ≠ ∅ :=
  fun hD => h ((ends_eq_empty_iff D).1 hD e)

open Classical in
def emptyEval {X : TangleSkeleton} {Y : Type*} (w : R) : (JacobiDiagram X Y →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun D => if D.ends = ∅ then w else 0

theorem emptyEval_relator {X : TangleSkeleton} {Y : Type*} (w : R) {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R true r) : emptyEval R w r = 0 := by
  cases hr with
  | iso h =>
    obtain ⟨σ, hσ, -⟩ := h
    simp only [emptyEval, map_sub, Finsupp.linearCombination_single, one_smul]
    split_ifs with h1 h2 h2
    · exact sub_self w
    · exact absurd ((ends_eq_empty_iff_of_isRelabel hσ).1 h1) h2
    · exact absurd ((ends_eq_empty_iff_of_isRelabel hσ).2 h2) h1
    · exact sub_self 0
  | as _ h =>
    obtain ⟨v, hv, hσ⟩ := h
    have hD := Finset.ne_empty_of_mem hv
    have hD' := (ends_eq_empty_iff_of_isRelabel hσ).not.1 hD
    simp only [emptyEval, map_add, Finsupp.linearCombination_single, one_smul, hD, hD',
      if_false, add_zero]
  | ihx _ h =>
    obtain ⟨u, u', hu, hp, h12, h23⟩ := h
    have h1 : _ ≠ ∅ := ends_ne_empty_of_pair_ne (e := .inner u 0) (by
      rw [hp]; exact fun h => hu (HalfEdge.inner.inj h).1.symm)
    have h2 := (ends_eq_empty_iff_of_isRelabel h12).not.1 h1
    have h3 := (ends_eq_empty_iff_of_isRelabel h23).not.1 h2
    simp only [emptyEval, map_add, Finsupp.linearCombination_single, one_smul, h1, h2, h3,
      if_false, add_zero]
  | @stu S T U h =>
    obtain ⟨v, j, t, t', htt, hS, -, hTU, hT⟩ := h
    have h1 : _ ≠ ∅ := ends_ne_empty_of_pair_ne (e := .inner v 0) (by rw [hS]; simp)
    have h2 : _ ≠ ∅ := ends_ne_empty_of_pair_ne (e := .foot j t) (by
      rw [hT, if_pos rfl]
      split_ifs
      · exact fun h => by simp only [HalfEdge.foot.injEq] at h; omega
      · intro h
        have := congrArg S.pair h
        rw [S.pair_pair, ← hS, S.pair_pair] at this
        exact absurd (HalfEdge.inner.inj this).2 (by decide))
    have h3 := (ends_eq_empty_iff_of_isRelabel hTU).not.1 h2
    simp only [emptyEval, map_add, map_sub, Finsupp.linearCombination_single, one_smul, h1, h2,
      h3, if_false, sub_zero, add_zero]

open Classical in
def circledEval {X : TangleSkeleton} {Y : Type*} (w : ℕ → R) : CircledJacobiSpace R X Y →ₗ[R] R :=
  Submodule.liftQ _ (Finsupp.linearCombination R fun p : JacobiDiagram X Y × ℕ =>
      if p.1.ends = ∅ then w p.2 else 0) (Submodule.span_le.2 fun x ⟨r, c, hr, hx⟩ => by
    rw [SetLike.mem_coe, LinearMap.mem_ker, hx, Finsupp.linearCombination_mapDomain]
    exact emptyEval_relator R (w c) hr)

open Classical in
theorem circledEval_diagram {X : TangleSkeleton} {Y : Type*} (w : ℕ → R) (D : JacobiDiagram X Y)
    (c : ℕ) : circledEval R w (diagram R D c) = if D.ends = ∅ then w c else 0 := by
  simp only [circledEval, diagram, Submodule.liftQ_apply, Finsupp.linearCombination_single,
    one_smul]

open Classical in
theorem isJoin_pos_of_ends_eq_empty {X : TangleSkeleton} {Y : Type*} {H : Type*} {p j : H → H}
    {ν : HalfEdge X Y → H} {F : JacobiDiagram X Y} {c : ℕ} (hJ : IsJoin p j ν F c)
    (hp : ∀ h, p (p h) = h) (hfin : Finite {h // j h ≠ h}) (h0 : H) (hh0 : j h0 ≠ h0)
    (hF : F.ends = ∅) : 0 < c := by
  obtain ⟨-, hjj, hjp, hsurj, hends, -, hc⟩ := hJ
  have step : ∀ h, j h ≠ h →
      j (if j h = h then h else p (j h)) ≠ (if j h = h then h else p (j h)) := by
    intro h hh
    rw [if_neg hh]
    intro hg
    have h2 := hjp (j h) (by rw [hjj]; exact fun e => hh e.symm)
    obtain ⟨e, he⟩ := hsurj (p (j h)) (by rw [hp]; exact fun e => h2 e.symm) hg
    have he' := (hends e).2 ⟨by rw [he, hp]; exact fun e => h2 e.symm, by rw [he]; exact hg⟩
    rw [hF] at he'
    exact Finset.notMem_empty _ he'
  have hall : ∀ k, j ((fun h => if j h = h then h else p (j h))^[k] h0) ≠
      (fun h => if j h = h then h else p (j h))^[k] h0 := by
    intro k
    induction k with
    | zero => exact hh0
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  have : Finite {h // j h ≠ h ∧ ∀ k, j ((fun h => if j h = h then h else p (j h))^[k] h) ≠
      (fun h => if j h = h then h else p (j h))^[k] h} :=
    Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : {h // j h ≠ h}))
      (fun a b hab => Subtype.ext (Subtype.mk.inj hab))
  rw [hc]
  exact Nat.card_pos_iff.2 ⟨⟨Quot.mk _ ⟨h0, hh0, hall⟩⟩, inferInstance⟩

theorem finite_legJoin_ne {X : TangleSkeleton} {Y : Type*} {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Finite {h : HalfEdge X (Y ⊕ Fin m) // legJoin π h ≠ h} := by
  refine Set.Finite.to_subtype ((Set.finite_range fun i : Fin m =>
    (HalfEdge.leg (.inr i) 0 : HalfEdge X (Y ⊕ Fin m))).subset fun h hh => ?_)
  rcases h with ⟨v, k⟩ | ⟨y | i, _ | n⟩ | ⟨j, t⟩
  · exact absurd rfl hh
  · exact absurd rfl hh
  · exact absurd rfl hh
  · exact ⟨i, rfl⟩
  · exact absurd rfl hh
  · exact absurd rfl hh

theorem pairingRelation_le_ker {X : TangleSkeleton} {Y : Type*} {n : ℕ} (hn : 0 < n) :
    pairingRelation R X Y n ≤ LinearMap.ker (circledEval R fun c => if c = 0 then 1 else 0) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨E, F, c, c₀, -, hJ, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
  refine Finset.sum_eq_zero fun π hπ => ?_
  have hπ' := (Finset.mem_filter.1 hπ).2
  simp only [circledEval_diagram]
  split_ifs with hF h0
  · have hpos := isJoin_pos_of_ends_eq_empty (hJ π hπ') E.pair_pair (finite_legJoin_ne π)
      (.leg (.inr ⟨0, by omega⟩) 0) (fun h => (hπ' ⟨0, by omega⟩).2
        (Sum.inr_injective (HalfEdge.leg.inj h).1)) hF
    omega
  · rfl
  · rfl

theorem instance_zero :
    pairingRelation ℤ (.twist 0) Unit 0 = ⊤ ∧
      diagram ℤ (emptyDiagram (.twist 0) Unit) 0 ∈ pairingRelation ℤ (.twist 0) Unit 0 :=
  ⟨pairingRelation_zero_eq_top ℤ, diagram_mem_pairingRelation_zero ℤ _ 0⟩

theorem not_pos_zero : ¬ 0 < (0 : ℕ) :=
  lt_irrefl 0

theorem not_isField_int_and_not_isEmpty_unit : ¬ IsField ℤ ∧ ¬ IsEmpty Unit :=
  ⟨Int.not_isField, fun h => h.false ()⟩

theorem not_mem_pairingRelation_one :
    diagram ℤ (emptyDiagram (.twist 0) Unit) 0 ∉ pairingRelation ℤ (.twist 0) Unit 1 := by
  intro h
  have h2 := pairingRelation_le_ker ℤ one_pos h
  rw [LinearMap.mem_ker, circledEval_diagram] at h2
  simp [emptyDiagram] at h2

theorem printed_case :
    diagram ℂ (emptyDiagram (.twist 0) Empty) 0 ∉ pairingRelation ℂ (.twist 0) Empty 1 := by
  intro h
  have h2 := pairingRelation_le_ker ℂ one_pos h
  rw [LinearMap.mem_ker, circledEval_diagram] at h2
  simp [emptyDiagram] at h2

end WideningPairingRelation
