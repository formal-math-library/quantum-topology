/-
Tests of circular planar graphs.
-/
import Mathlib.Tactic
import Canon.Graph.Planar.Sanity
import Canon.Lemmas.Links3.Graph.TwoChords
import Canon.Published3.Graph.CircularPlanar

/-!
# Circular planar graphs, tested

Circular planar graphs are planar, and without boundary vertices the two notions agree. The boundary
vertices may be listed from any of them on and in either direction. The complete graph on four
vertices has no drawing with all its vertices on the boundary. Two disjoint edges have one, unless
their ends alternate.
-/

namespace Published3.CircularPlanarSanity

open Graph CombinatorialMapB

variable {α β : Type*} {n : ℕ} {G : Graph α β} {v w : Fin n → α}

/-- Property. A new vertex can be joined to the boundary vertices of a circular planar graph. -/
theorem isPlanar_addApex (h : IsCircularPlanar G v) : (addApex G v).IsPlanar := by
  obtain ⟨-, -, hV, hE, base, σ, hrot, -, heuler⟩ := h
  exact ⟨((hV.union (Set.finite_range v)).image _).insert _,
    (hE.image _).union (Set.finite_range _), base, σ, hrot, heuler⟩

/-- Property. A circular planar graph is planar. -/
theorem IsCircularPlanar.isPlanar (h : IsCircularPlanar G v) : G.IsPlanar := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · exact isPlanar_of_edgeSet_empty G (Set.toFinite _)
      (Set.eq_empty_of_forall_notMem fun e he => hα.elim (G.exists_isLink_of_mem_edgeSet he).choose)
  have hmem (e : ↥E(G)) : .inl e.1 ∈ E((addApex G v).deleteVerts {none}) := by
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    exact IsLink.edge_mem ((deleteVerts_isLink _ _).2 ⟨⟨x, y, hxy, rfl, rfl⟩, by simp, by simp⟩)
  have hinl : Function.Bijective fun e : ↥E(G) =>
      (⟨.inl e, hmem e⟩ : ↥E((addApex G v).deleteVerts {none})) := by
    constructor
    · exact fun e f h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
    · rintro ⟨e | i, he⟩
      · obtain ⟨p, q, hl⟩ := exists_isLink_of_mem_edgeSet he
        obtain ⟨⟨x, y, hxy, -⟩, -⟩ := (deleteVerts_isLink _ _).1 hl
        exact ⟨⟨e, hxy.edge_mem⟩, rfl⟩
      · obtain ⟨p, q, hl⟩ := exists_isLink_of_mem_edgeSet he
        obtain ⟨hl, hp, hq⟩ := (deleteVerts_isLink _ _).1 hl
        rcases Sym2.eq_iff.1 hl with h | h
        exacts [(hp h.1).elim, (hq h.2).elim]
  refine ((isPlanar_addApex h).deleteVerts {none}).of_iso h.2.2.1 (·.getD x₀) ?_
    (Equiv.ofBijective _ hinl).symm ?_
  · rintro (_ | x) hx (_ | y) hy h
    · rfl
    · exact (hx.2 rfl).elim
    · exact (hy.2 rfl).elim
    · exact congrArg some h
  · intro e
    obtain ⟨e, rfl⟩ := (Equiv.ofBijective _ hinl).surjective e
    rw [Equiv.symm_apply_apply]
    intro p q hl
    obtain ⟨⟨x, y, hxy, rfl, rfl⟩, -⟩ := (deleteVerts_isLink _ _).1 hl
    exact hxy

/-- Property. Without boundary vertices a circular planar graph is a planar graph. -/
theorem isCircularPlanar_zero_iff {v : Fin 0 → α} : IsCircularPlanar G v ↔ G.IsPlanar := by
  refine ⟨IsCircularPlanar.isPlanar, fun h => ?_⟩
  have h' : (addApex G v).IsPlanar := h.of_iso
    ((h.1.union (Set.finite_range v)).image _ |>.insert _) some (Option.some_injective α).injOn
    ((Equiv.Set.image _ _ Sum.inl_injective).trans (Equiv.setCongr (by simp [addApex])))
    fun e x y h => ⟨x, y, h, rfl, rfl⟩
  obtain ⟨-, -, base, σ, hrot, heuler⟩ := h'
  exact ⟨Function.injective_of_subsingleton v, fun i => i.elim0, h.1, h.2.1, base, σ, hrot,
    fun i => i.elim0, heuler⟩

/-- Renaming the boundary vertices renames the new edges. -/
def edgeEquiv (G : Graph α β) (v w : Fin n → α) (τ : Equiv.Perm (Fin n)) :
    ↥E(addApex G v) ≃ ↥E(addApex G w) :=
  (Equiv.sumCongr (Equiv.refl β) τ).subtypeEquiv (by
    rintro (e | i)
    · simp [addApex]
    · exact iff_of_true (.inr ⟨i, rfl⟩) (.inr ⟨τ i, rfl⟩))

/-- A circular planar graph stays circular planar when its boundary vertices are renamed and another
rotation system is taken whose order at the new vertex fits the new names. -/
theorem isCircularPlanar_of_perm (h : IsCircularPlanar G v) (τ : Equiv.Perm (Fin n))
    (hw : ∀ i, w (τ i) = v i) {base : ↥E(addApex G v) × Bool → Option α}
    {σ : Equiv.Perm (↥E(addApex G v) × Bool)} (hrot : (addApex G v).IsRotationSystem base σ)
    (hσ : ∀ i, base (⟨.inr i, .inr ⟨i, rfl⟩⟩, false) = none ∧
      σ (⟨.inr i, .inr ⟨i, rfl⟩⟩, false) =
        (⟨.inr (τ.symm (finRotate n (τ i))), .inr ⟨τ.symm (finRotate n (τ i)), rfl⟩⟩, false))
    (heuler : (addApex G v).numDartOrbits {σ} +
        (addApex G v).numDartOrbits {σ * (addApex G v).dartFlip} =
      E(addApex G v).ncard + 2 * (addApex G v).numDartOrbits {σ, (addApex G v).dartFlip}) :
    IsCircularPlanar G w := by
  have hmem (i : Fin n) : w i = v (τ.symm i) := by rw [← hw, Equiv.apply_symm_apply]
  have hlink (e : ↥E(addApex G v)) {p q : Option α} (hl : (addApex G v).IsLink e p q) :
      (addApex G w).IsLink (edgeEquiv G v w τ e) p q := by
    obtain ⟨e | i, he⟩ := e
    · exact hl
    · exact hl.trans (congrArg (fun x => s(none, some x)) (hw i).symm)
  obtain ⟨hrot', -, h1, h2, h3⟩ := isRotationSystem_of_certificate (addApex G w)
    (Equiv.prodCongr (edgeEquiv G v w τ) (Equiv.refl Bool)) σ (addApex G v).dartFlip base
    (fun _ => rfl) (fun d => hlink _ (hrot.isLink_base d)) hrot.2.1 hrot.2.2
  refine ⟨fun i j hij => τ.symm.injective (h.1 ?_), fun i => hmem i ▸ h.2.1 _, h.2.2.1, h.2.2.2.1,
    _, _, hrot', fun i => ?_, ?_⟩
  · rw [← hmem, ← hmem, hij]
  · have hi : (Equiv.prodCongr (edgeEquiv G v w τ) (Equiv.refl Bool)).symm
        (⟨.inr i, .inr ⟨i, rfl⟩⟩, false) = (⟨.inr (τ.symm i), .inr ⟨_, rfl⟩⟩, false) := rfl
    refine ⟨(congrArg base hi).trans (hσ _).1, ?_⟩
    rw [Equiv.permCongr_apply, hi, (hσ _).2]
    simp [edgeEquiv]
  · rw [h1, h2, h3]
    have hE : E(addApex G w).ncard = E(addApex G v).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr (edgeEquiv G v w τ)).symm
    rw [hE]
    exact heuler

/-- Property. Any boundary vertex can be the first one. -/
theorem isCircularPlanar_comp_finRotate (h : IsCircularPlanar G v) :
    IsCircularPlanar G (v ∘ finRotate n) := by
  obtain ⟨-, -, -, -, base, σ, hrot, hσ, heuler⟩ := id h
  refine isCircularPlanar_of_perm h (finRotate n).symm (fun i => ?_) hrot (fun i => ?_) heuler
  · exact congrArg v ((finRotate n).apply_symm_apply i)
  · rw [Equiv.symm_symm, Equiv.apply_symm_apply]
    exact hσ i

/-- The inverse of a rotation has as many faces as the rotation. -/
theorem numOrbits_inv_mul {D : Type*} (σ α : Equiv.Perm D) (hα : ∀ d, α (α d) = d) :
    numOrbits ({σ⁻¹ * α} : Set (Equiv.Perm D)) = numOrbits ({σ * α} : Set (Equiv.Perm D)) := by
  have h : α⁻¹ = α := Equiv.ext fun d => Equiv.Perm.inv_eq_iff_eq.2 (hα d).symm
  rw [numOrbits_singleton, numOrbits_singleton]
  refine Nat.card_congr (Quotient.congr α fun x y => ?_)
  change (σ⁻¹ * α).SameCycle x y ↔ (σ * α).SameCycle (α x) (α y)
  rw [← Equiv.Perm.sameCycle_inv, mul_inv_rev, inv_inv, h,
    show α * σ = α * (σ * α) * α⁻¹ by simp [mul_assoc],
    Equiv.Perm.sameCycle_conj, h]

/-- Property. The drawing can be reflected, so the cyclic order can be read either way. -/
theorem isCircularPlanar_comp_rev (h : IsCircularPlanar G v) :
    IsCircularPlanar G (v ∘ Fin.rev) := by
  obtain ⟨-, -, -, -, base, σ, hrot, hσ, heuler⟩ := id h
  refine isCircularPlanar_of_perm h Fin.revPerm (fun i => ?_) (σ := σ⁻¹) (base := base) ?_ ?_ ?_
  · simp
  · refine ⟨hrot.1, fun d => ?_, fun d d' h => ?_⟩
    · rw [← hrot.2.1 (σ⁻¹ d), Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    · exact Equiv.Perm.sameCycle_inv.2 (hrot.2.2 d d' h)
  · intro i
    have : NeZero n := ⟨fun h => (Fin.cast h i).elim0⟩
    refine ⟨(hσ i).1, ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, (hσ _).2]
    simp [Fin.rev_add]
  · have h1 : (addApex G v).numDartOrbits {σ⁻¹} = (addApex G v).numDartOrbits {σ} := by
      unfold numDartOrbits
      rw [← Set.inv_singleton, Subgroup.closure_inv]
    have h2 : (addApex G v).numDartOrbits {σ⁻¹, (addApex G v).dartFlip} =
        (addApex G v).numDartOrbits {σ, (addApex G v).dartFlip} := by
      rw [numDartOrbits_eq_numOrbits, numDartOrbits_eq_numOrbits, numOrbits_pair, numOrbits_pair,
        show Equiv.Perm.SameCycle.setoid σ⁻¹ = Equiv.Perm.SameCycle.setoid σ from
          Setoid.ext fun _ _ => Equiv.Perm.sameCycle_inv]
    rw [h1, h2, numDartOrbits_eq_numOrbits, numDartOrbits_eq_numOrbits,
      numOrbits_inv_mul _ _ (dartFlip_dartFlip _)]
    exact heuler

/-- Non-example. The complete graph on four vertices is planar, but it has no drawing with all
vertices on the outer face. -/
theorem not_isCircularPlanar_completeGraph :
    ¬ IsCircularPlanar (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) id := by
  intro h
  let f : Sym2 (Fin 4) ⊕ Fin 4 → Sym2 (Fin 5) :=
    Sum.elim (Sym2.map Fin.succ) fun i => s(0, i.succ)
  have hf : Set.BijOn f E(addApex (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) id)
      E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 5))) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ (⟨e, he, rfl⟩ | ⟨i, rfl⟩)
      · induction e with | _ x y => simpa [f] using he
      · simp [f, (Fin.succ_ne_zero i).symm]
    · rintro (e | i) - (e' | i') - h
      · exact congrArg _ (Sym2.map.injective (Fin.succ_injective 4) h)
      · have h0 : (0 : Fin 5) ∈ f (.inl e) := h ▸ Sym2.mem_mk_left 0 _
        simp [f] at h0
      · have h0 : (0 : Fin 5) ∈ f (.inl e') := h ▸ Sym2.mem_mk_left 0 _
        simp [f] at h0
      · simpa [f] using h
    · intro e he
      induction e with | _ x y => ?_
      cases x using Fin.cases with
      | zero =>
        cases y using Fin.cases with
        | zero => simp at he
        | succ y => exact ⟨.inr y, .inr ⟨y, rfl⟩, rfl⟩
      | succ x =>
        cases y using Fin.cases with
        | zero => exact ⟨.inr x, .inr ⟨x, rfl⟩, Sym2.eq_swap⟩
        | succ y => exact ⟨.inl s(x, y), .inl ⟨s(x, y), by simpa using he, rfl⟩, rfl⟩
  refine not_isPlanar_completeGraph le_rfl ((isPlanar_addApex h).of_iso (Set.toFinite _)
    (fun p => p.elim 0 Fin.succ) ?_ (Equiv.ofBijective _ hf.bijective) ?_)
  · rintro (_ | x) - (_ | y) - h
    · rfl
    · exact (Fin.succ_ne_zero y h.symm).elim
    · exact (Fin.succ_ne_zero x h).elim
    · exact congrArg some (Fin.succ_injective _ h)
  · rintro ⟨e | i, he⟩ p q hl
    · obtain ⟨x, y, hl, rfl, rfl⟩ := hl
      obtain ⟨rfl, h⟩ := hl
      simpa [f] using h
    · rcases Sym2.eq_iff.1 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [f, (Fin.succ_ne_zero i).symm]

/-- The two chords with a new vertex have six edges. -/
theorem mem_edgeSet_addApex (w : Fin 4 → Fin 4) (e : Fin 2 ⊕ Fin 4) :
    e ∈ E(addApex twoChords w) := by
  rcases e with e | i
  exacts [.inl ⟨e, trivial, rfl⟩, .inr ⟨i, rfl⟩]

/-- The two chords with a new vertex have six edges. -/
theorem ncard_edgeSet_addApex (w : Fin 4 → Fin 4) : E(addApex twoChords w).ncard = 6 := by
  rw [Set.eq_univ_of_forall (mem_edgeSet_addApex w), Set.ncard_univ, Nat.card_eq_fintype_card]
  rfl

/-- The darts of the two chords with a new vertex. -/
def chordDart (w : Fin 4 → Fin 4) : (Fin 2 ⊕ Fin 4) × Bool ≃ ↥E(addApex twoChords w) × Bool :=
  Equiv.prodCongr (Equiv.subtypeUnivEquiv (mem_edgeSet_addApex w)).symm (Equiv.refl Bool)

/-- Value. The two edges can be drawn side by side in a disc. -/
theorem isCircularPlanar_twoChords : IsCircularPlanar twoChords ![0, 2, 1, 3] := by
  let base₀ : (Fin 2 ⊕ Fin 4) × Bool → Option (Fin 4)
    | (.inl e, false) => some (twoChordsStart e)
    | (.inl e, true) => some (twoChordsEnd e)
    | (.inr _, false) => none
    | (.inr i, true) => some (![0, 2, 1, 3] i)
  let σ₀ : Equiv.Perm ((Fin 2 ⊕ Fin 4) × Bool) :=
    { toFun
        | (.inl e, false) => (.inr (![0, 2] e), true)
        | (.inl e, true) => (.inr (![1, 3] e), true)
        | (.inr i, false) => (.inr (finRotate 4 i), false)
        | (.inr i, true) => (.inl (![0, 0, 1, 1] i), ![false, true, false, true] i)
      invFun
        | (.inl e, false) => (.inr (![0, 2] e), true)
        | (.inl e, true) => (.inr (![1, 3] e), true)
        | (.inr i, false) => (.inr ((finRotate 4).symm i), false)
        | (.inr i, true) => (.inl (![0, 0, 1, 1] i), ![false, true, false, true] i)
      left_inv := by decide +kernel
      right_inv := by decide +kernel }
  let α₀ : Equiv.Perm ((Fin 2 ⊕ Fin 4) × Bool) := Equiv.prodCongr (Equiv.refl _) Equiv.boolNot
  let tab {κ : Type} (a b : Fin 2 → κ) (c d : Fin 4 → κ) : (Fin 2 ⊕ Fin 4) × Bool → κ
    | (.inl e, false) => a e
    | (.inl e, true) => b e
    | (.inr i, false) => c i
    | (.inr i, true) => d i
  have hV : numOrbits ({σ₀} : Set (Equiv.Perm _)) = 5 :=
    numOrbits_singleton_eq_of_table σ₀ (tab ![0, 2] ![1, 3] ![4, 4, 4, 4] ![0, 1, 2, 3])
      ![(.inl 0, false), (.inl 0, true), (.inl 1, false), (.inl 1, true), (.inr 0, false)] 4
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hF : numOrbits ({σ₀ * α₀} : Set (Equiv.Perm _)) = 3 :=
    numOrbits_singleton_eq_of_table (σ₀ * α₀) (tab ![0, 0] ![1, 2] ![0, 1, 0, 2] ![1, 0, 2, 0])
      ![(.inl 0, false), (.inl 0, true), (.inl 1, true)] 6
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hC : numOrbits ({σ₀, α₀} : Set (Equiv.Perm _)) = 1 :=
    numOrbits_pair_eq_of_table σ₀ α₀ (fun _ => 0) (fun _ => (.inl 0, false))
      (tab ![[], [true, false, true, true, false, true]]
        ![[false], [true, false, true, true, true, false, true]]
        ![[false, true], [true, false, true], [true, true, false, true],
          [true, true, true, false, true]]
        ![[true], [true, false], [false, true, true, false, true],
          [false, true, true, true, false, true]])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨hrot, -, h1, h2, h3⟩ := isRotationSystem_of_certificate (addApex twoChords ![0, 2, 1, 3])
    (chordDart _) σ₀ α₀ base₀ (fun _ => rfl) (by
      rintro ⟨e | i, _ | _⟩
      exacts [⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, Sym2.eq_swap, rfl, rfl⟩, rfl, Sym2.eq_swap])
    (by decide +kernel) (by decide +kernel)
  refine ⟨by decide +kernel, fun _ => trivial, Set.toFinite _, Set.toFinite _, _, _, hrot,
    fun i => ⟨rfl, rfl⟩, ?_⟩
  rw [h1, h2, h3, hV, hF, hC, ncard_edgeSet_addApex]

/-- Two points that form a cycle of a permutation are exchanged by it. -/
theorem apply_eq_of_sameCycle_pair {D κ : Type*} {σ : Equiv.Perm D} {base : D → κ}
    (hb : ∀ d, base (σ d) = base d) {x y : D} (hxy : x ≠ y) (h : σ.SameCycle x y)
    (hx : ∀ z, base z = base x → z = x ∨ z = y) : σ x = y := by
  refine (hx (σ x) (hb x)).resolve_left fun hfix => hxy ?_
  obtain ⟨i, hi⟩ := h
  exact (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix i).symm.trans hi

/-- Four points on a circle, with a ray `a i` outside, its other end `l i` and the end `c i` of a
chord at each of them: when the chords cross, there is only one face. -/
theorem numOrbits_eq_one_of_crossing {D : Type*} {σ α : Equiv.Perm D} {a l c : Fin 4 → D}
    (hall : ∀ d, ∃ i, d = a i ∨ d = l i ∨ d = c i) (ha : ∀ i, α (a i) = l i)
    (hl : ∀ i, α (l i) = a i) (hc : ∀ i, α (c i) = c (i + 2)) (hσa : ∀ i, σ (a i) = a (i + 1))
    (hσl : ∀ i, σ (l i) = c i) (hσc : ∀ i, σ (c i) = l i) :
    numOrbits ({σ * α} : Set (Equiv.Perm D)) = 1 := by
  have h1 (i : Fin 4) : (σ * α).SameCycle (a i) (c i) := ⟨1, (congrArg σ (ha i)).trans (hσl i)⟩
  have h2 (i : Fin 4) : (σ * α).SameCycle (c i) (l (i + 2)) :=
    ⟨1, (congrArg σ (hc i)).trans (hσc (i + 2))⟩
  have h3 (i : Fin 4) : (σ * α).SameCycle (l i) (a (i + 1)) :=
    ⟨1, (congrArg σ (hl i)).trans (hσa i)⟩
  have h4 (i : Fin 4) : (σ * α).SameCycle (a i) (a (i + 3)) := by
    have h := (h1 i).trans ((h2 i).trans (h3 (i + 2)))
    rwa [add_assoc] at h
  have h5 (i : Fin 4) : (σ * α).SameCycle (a 0) (a i) := by
    fin_cases i
    · exact .refl _ _
    · exact (h4 0).trans ((h4 3).trans (h4 2))
    · exact (h4 0).trans (h4 3)
    · exact h4 0
  refine numOrbits_eq_one (a 0) fun d => ?_
  obtain ⟨i, hi⟩ : (σ * α).SameCycle (a 0) d := by
    obtain ⟨i, rfl | rfl | rfl⟩ := hall d
    exacts [h5 i, (h5 (i + 1)).trans (h3 i).symm, (h5 i).trans (h1 i)]
  exact ⟨(σ * α) ^ i, zpow_mem (Subgroup.subset_closure (Set.mem_singleton _)) i, hi⟩

/-- Non-example. The two edges are crossing chords when their ends alternate on the circle. -/
theorem not_isCircularPlanar_twoChords : ¬ IsCircularPlanar twoChords id := by
  rintro ⟨-, -, -, -, base, σ, hrot, hσ, heuler⟩
  let a (i : Fin 4) : ↥E(addApex twoChords id) × Bool := chordDart _ (.inr i, false)
  let l (i : Fin 4) : ↥E(addApex twoChords id) × Bool := chordDart _ (.inr i, true)
  have ha (i : Fin 4) : base (a i) = none := (hσ i).1
  have hl (i : Fin 4) : base (l i) = some i := by
    rcases Sym2.eq_iff.1 (hrot.1 (a i).1) with h | h
    exacts [h.2, absurd ((ha i).symm.trans h.1) (by simp)]
  have hc (e : Fin 2) : ∃ t : Bool, base (chordDart _ (.inl e, t)) = some (twoChordsStart e) ∧
      base (chordDart _ (.inl e, !t)) = some (twoChordsEnd e) := by
    obtain ⟨x, y, hxy, hx, hy⟩ := hrot.1 (chordDart _ (.inl e, false)).1
    rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨false, hx, hy⟩, ⟨true, hy, hx⟩]
  obtain ⟨t, h0, h2⟩ := hc 0
  obtain ⟨t', h1, h3⟩ := hc 1
  let c : Fin 4 → ↥E(addApex twoChords id) × Bool :=
    ![chordDart _ (.inl 0, t), chordDart _ (.inl 1, t'), chordDart _ (.inl 0, !t),
      chordDart _ (.inl 1, !t')]
  have hc (i : Fin 4) : base (c i) = some i := by fin_cases i <;> assumption
  have hall (d) : ∃ i, d = a i ∨ d = l i ∨ d = c i := by
    obtain ⟨⟨e | i, b⟩, rfl⟩ := (chordDart _).surjective d
    · fin_cases e
      · rcases Bool.eq_or_eq_not b t with rfl | rfl
        exacts [⟨0, .inr (.inr rfl)⟩, ⟨2, .inr (.inr rfl)⟩]
      · rcases Bool.eq_or_eq_not b t' with rfl | rfl
        exacts [⟨1, .inr (.inr rfl)⟩, ⟨3, .inr (.inr rfl)⟩]
    · cases b
      exacts [⟨i, .inl rfl⟩, ⟨i, .inr (.inl rfl)⟩]
  have hlc (i : Fin 4) (z) (hz : base z = some i) : z = l i ∨ z = c i := by
    obtain ⟨j, rfl | rfl | rfl⟩ := hall z
    · exact absurd ((ha j).symm.trans hz) (by simp)
    · exact .inl (congrArg l (Option.some_injective _ ((hl j).symm.trans hz)))
    · exact .inr (congrArg c (Option.some_injective _ ((hc j).symm.trans hz)))
  have hne (i : Fin 4) : l i ≠ c i := by
    intro h
    have h' := congrArg (fun d => ((chordDart _).symm d).1) h
    fin_cases i <;> simp [l, c] at h'
  have hF : (addApex twoChords id).numDartOrbits {σ * (addApex twoChords id).dartFlip} = 1 := by
    refine numOrbits_eq_one_of_crossing (a := a) (l := l) (c := c) hall (fun _ => rfl)
      (fun _ => rfl) ?_ (fun i => ?_) (fun i => ?_) fun i => ?_
    · intro i
      fin_cases i <;> cases t <;> cases t' <;> rfl
    · exact (hσ i).2.trans (congrArg a (finRotate_apply i))
    · exact apply_eq_of_sameCycle_pair hrot.2.1 (hne i)
        (hrot.2.2 _ _ ((hl i).trans (hc i).symm)) fun z hz => hlc i z (hz.trans (hl i))
    · exact apply_eq_of_sameCycle_pair hrot.2.1 (hne i).symm
        (hrot.2.2 _ _ ((hc i).trans (hl i).symm)) fun z hz => (hlc i z (hz.trans (hc i))).symm
  have hV : (addApex twoChords id).numDartOrbits {σ} ≤ 5 := by
    rw [hrot.numDartOrbits_eq]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp [Set.ncard_univ])
  have hC : 0 < (addApex twoChords id).numDartOrbits {σ, (addApex twoChords id).dartFlip} :=
    have : Nonempty (↥E(addApex twoChords id) × Bool) := ⟨a 0⟩
    numOrbits_pos _
  rw [ncard_edgeSet_addApex, hF] at heuler
  omega

end Published3.CircularPlanarSanity
