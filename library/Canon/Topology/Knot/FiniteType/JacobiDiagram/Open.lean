import Canon.Topology.Knot.FiniteType.JacobiDiagram.Closed


noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

variable {Y : Type*}

/-- An isomorphism of the underlying graphs of two open Jacobi diagrams: a bijection between
their half-edges, with a bijection between their trivalent vertices, that respects incidence and
the edges and says nothing about the cyclic orders; a leg goes to a leg with the same label.

See more: cdm-vassiliev-book p.143
See more: cdm-vassiliev-book p.143
Convention: legs carry labels in `Y`, which are kept; the source has one label. A univalent vertex is given by its half-edge. -/
structure GraphIso (D D' : JacobiDiagram (.twist 0) Y) where
  toEquiv : D.ends ≃ D'.ends
  vertexEquiv : {v : ℕ // HalfEdge.inner v 0 ∈ D.ends} ≃ {v : ℕ // HalfEdge.inner v 0 ∈ D'.ends}
  map_pair : ∀ e e' : D.ends, D.pair e = e' → D'.pair (toEquiv e) = toEquiv e'
  map_inner : ∀ (v : {v : ℕ // HalfEdge.inner v 0 ∈ D.ends}) (k : Fin 3), ∃ k' : Fin 3,
    (toEquiv ⟨.inner v k, D.inner_mem v 0 k v.2⟩ : HalfEdge (.twist 0) Y) =
      .inner (vertexEquiv v) k'
  map_leg : ∀ (e : D.ends) (y : Y) (n : ℕ), (e : HalfEdge (.twist 0) Y) = .leg y n →
    ∃ m, (toEquiv e : HalfEdge (.twist 0) Y) = .leg y m

/-- A graph isomorphism keeps the cyclic order at a trivalent vertex when it moves the three
slots there to those of the image vertex by a rotation. -/
def GraphIso.KeepsOrder {D D' : JacobiDiagram (.twist 0) Y} (f : GraphIso D D')
    (v : {v : ℕ // HalfEdge.inner v 0 ∈ D.ends}) : Prop :=
  ∃ r : Fin 3, ∀ k : Fin 3,
    (f.toEquiv ⟨.inner v k, D.inner_mem v 0 k v.2⟩ : HalfEdge (.twist 0) Y) =
      .inner (f.vertexEquiv v) (k + r)

/-- An automorphism of the graph of an open Jacobi diagram is an anti-automorphism when the
number of trivalent vertices at which it reverses the cyclic order, that is, does not keep it,
is odd.

See more: cdm-vassiliev-book p.143
See more: cdm-vassiliev-book p.143 -/
def GraphIso.IsAntiAutomorphism {D : JacobiDiagram (.twist 0) Y} (f : GraphIso D D) : Prop :=
  Odd {v | ¬ f.KeepsOrder v}.ncard

def strut : JacobiDiagram (.twist 0) Unit where
  ends := {.leg () 0, .leg () 1}
  pair | .leg _ 0 => .leg () 1 | .leg _ 1 => .leg () 0 | e => e
  pair_pair := by rintro (_ | ⟨_, _ | _ | n⟩ | _) <;> rfl
  pair_eq_self := by
    rintro (_ | ⟨_, _ | _ | n⟩ | _) <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, HalfEdge.leg.injEq,
        zero_add, Nat.add_eq_zero_iff, Nat.add_eq_right, one_ne_zero, zero_ne_one, and_false,
        and_self, or_self, or_false, or_true, not_false_eq_true, not_true_eq_false]
  inner_mem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, imp_self,
      implies_true]

def wheel (n : ℕ) : JacobiDiagram (.twist 0) Unit where
  ends := (Finset.range n).biUnion fun v => {.inner v 0, .inner v 1, .inner v 2, .leg () v}
  pair
    | .inner v k => if v < n then (if k = 0 then .leg () v else if k = 1 then
        .inner (if v + 1 = n then 0 else v + 1) 2 else .inner (if v = 0 then n - 1 else v - 1) 1)
        else .inner v k
    | .leg _ m => if m < n then .inner m 0 else .leg () m
    | e => e
  pair_pair := by
    rintro (⟨v, k⟩ | ⟨⟨⟩, m⟩ | e)
    · by_cases hv : v < n <;> fin_cases k <;>
        simp only [hv, ↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
          Fin.reduceEq, one_ne_zero, ite_eq_left_iff, Nat.add_eq_zero_iff, and_false, imp_false,
          Decidable.not_not] <;>
        split_ifs <;>
        simp only [Fin.isValue, HalfEdge.inner.injEq, Fin.reduceEq, add_tsub_cancel_right,
          Nat.add_eq_left, one_ne_zero, and_true, and_false, and_self] <;>
        omega
    · by_cases hm : m < n <;> simp only [hm, ↓reduceIte, Fin.isValue]
    · rfl
  pair_eq_self := by
    rintro (⟨v, k⟩ | ⟨⟨⟩, m⟩ | ⟨j, t⟩)
    · by_cases hv : v < n <;> fin_cases k <;>
        simp only [hv, ↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
          reduceCtorEq, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton, HalfEdge.inner.injEq, Fin.reduceEq, zero_ne_one, one_ne_zero,
          and_true, and_false, or_self, or_false, false_or, exists_eq_right', not_true_eq_false,
          not_false_eq_true]
    · by_cases hm : m < n <;>
        simp only [hm, ↓reduceIte, Fin.isValue, reduceCtorEq, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, HalfEdge.leg.injEq, true_and,
          false_or, exists_eq_right', not_true_eq_false, not_false_eq_true]
    · exact j.elim Fin.elim0 Fin.elim0
  inner_mem v k k' h := by
    simp only [Fin.isValue, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert,
      HalfEdge.inner.injEq, Finset.mem_singleton, reduceCtorEq, or_false] at h ⊢
    fin_cases k' <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        zero_ne_one, one_ne_zero, and_true, and_false, or_self, or_false, false_or,
        exists_eq_right'] <;>
      omega

def tripod [DecidableEq Y] (ℓ : Fin 3 → Y) : JacobiDiagram (.twist 0) Y where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .leg (ℓ 0) 0, .leg (ℓ 1) 1, .leg (ℓ 2) 2}
  pair
    | .inner 0 k => .leg (ℓ k) k
    | .leg y n => if h : n < 3 then (if y = ℓ ⟨n, h⟩ then .inner 0 ⟨n, h⟩ else .leg y n)
        else .leg y n
    | e => e
  pair_pair := by
    rintro (⟨_ | v, k⟩ | ⟨y, n⟩ | e)
    · fin_cases k <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.coe_ofNat_eq_mod,
          Nat.zero_mod, Nat.one_mod, Nat.mod_succ, Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.lt_add_one,
          ↓reduceDIte, ↓reduceIte]
    · rfl
    · by_cases hn : n < 3 <;> simp only [hn, dite_true, dite_false]
      split_ifs with hy <;> simp only [hy, ↓reduceIte, dite_eq_ite, ite_self]
    · rfl
  pair_eq_self := by
    rintro (⟨_ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
    · fin_cases k <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.coe_ofNat_eq_mod,
          Nat.zero_mod, Nat.one_mod, Nat.mod_succ, reduceCtorEq, Finset.mem_insert,
          Finset.mem_singleton, HalfEdge.inner.injEq, Fin.reduceEq, zero_ne_one, one_ne_zero,
          and_false, or_self, or_false, or_true, not_true_eq_false]
    · simp only [Fin.isValue, Finset.mem_insert, HalfEdge.inner.injEq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, false_and, reduceCtorEq, Finset.mem_singleton, or_self,
        not_false_eq_true]
    · by_cases hn : n < 3 <;> simp only [hn, dite_true, dite_false]
      · split_ifs with hy
        · subst hy; interval_cases n <;>
            simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.mem_insert,
              Finset.mem_singleton, reduceCtorEq, HalfEdge.leg.injEq, zero_ne_one, one_ne_zero,
              OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
              and_false, or_self, or_false, or_true, not_true_eq_false]
        · simp only [Fin.isValue, Finset.mem_insert, reduceCtorEq, HalfEdge.leg.injEq,
            Finset.mem_singleton, false_or, not_or, not_and, true_iff]
          refine ⟨?_, ?_, ?_⟩ <;> rintro rfl rfl <;> exact hy rfl
      · simp only [Fin.isValue, Finset.mem_insert, reduceCtorEq, HalfEdge.leg.injEq,
          Finset.mem_singleton, false_or, not_or, not_and, true_iff]
        omega
    · exact j.elim Fin.elim0 Fin.elim0
  inner_mem v k k' h := by
    simp only [Fin.isValue, Finset.mem_insert, HalfEdge.inner.injEq, reduceCtorEq,
      Finset.mem_singleton, or_self, or_false] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> fin_cases k' <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        Finset.mem_insert, HalfEdge.inner.injEq, zero_ne_one, one_ne_zero, and_false,
        reduceCtorEq, Finset.mem_singleton, or_self, or_false, or_true]

variable {X : TangleSkeleton}

def HasComponentLegs (D : JacobiDiagram X Y) (κ : Multiset ℕ) : Prop :=
  ∃ c : Fin (Multiset.card κ) ≃ D.components,
    Finset.univ.val.map (fun i => ((c i : Set (HalfEdge X Y)) ∩ ↑D.legs).ncard) = κ

def loopNumber (D : JacobiDiagram X Y) : ℕ :=
  D.ends.card / 2 + D.components.ncard - ((D.ends.filter (·.isInner)).card / 3 + D.legs.card)

end JacobiDiagram

namespace JacobiAlgebra

open JacobiDiagram

variable (R : Type*) [CommRing R] (L : Type*)

def legGradedPart (n k : ℕ) : Submodule R (JacobiAlgebra R L) :=
  Submodule.span R ((fun D => RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) ''
    {D | D.IsBoundaryConnected ∧ D.degree = n ∧ D.legs.card = k})

def componentGradedPart (n : ℕ) (κ : Multiset ℕ) : Submodule R (JacobiAlgebra R L) :=
  Submodule.span R ((fun D => RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) ''
    {D | D.IsBoundaryConnected ∧ D.degree = n ∧ D.HasComponentLegs κ})

def loopGradedPart (n k l : ℕ) : Submodule R (JacobiAlgebra R L) :=
  Submodule.span R ((fun D => RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) ''
    {D | D.IsBoundaryConnected ∧ D.degree = n ∧ D.legs.card = k ∧ D.loopNumber = l})

open Classical in
def orientationReversal : JacobiAlgebra R L →ₐ[R] JacobiAlgebra R L :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun D : JacobiDiagram (.twist 0) L =>
    (-1 : R) ^ D.legs.card • RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D), by
    have hl : ∀ {σ : Equiv.Perm (HalfEdge (.twist 0) L)} {D D' : JacobiDiagram (.twist 0) L},
        IsRelabel σ D D' → (∀ e, (σ e).isInner = e.isInner) → D'.legs.card = D.legs.card := by
      intro σ D D' h hi
      have hm : ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
        rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
      have : D'.legs = D.legs.map σ.toEmbedding := by
        ext e; obtain ⟨e, rfl⟩ := σ.surjective e
        simp only [legs, Finset.mem_map_equiv, Finset.mem_filter, Equiv.symm_apply_apply, hm, hi]
      rw [this, Finset.card_map]
    have hsw : ∀ (u w : ℕ) (k k' : Fin 3) (e : HalfEdge (.twist 0) L),
        (Equiv.swap (.inner u k) (.inner w k') e).isInner = e.isInner := by
      intro u w k k' e; rw [Equiv.swap_apply_def]
      split_ifs with h1 h2 <;> (try subst h1) <;> (try subst h2) <;> rfl
    intro a b h
    induction h with
    | @union D E F h =>
      have hF : F.legs = D.legs ∪ E.legs := by
        ext e; simp only [legs, Finset.mem_filter, Finset.mem_union, h.2.1, or_and_right]
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
        smul_mul_smul_comm, ← pow_add, ← map_mul, RingQuot.mkAlgHom_rel R (AlgRel.union h), hF,
        Finset.card_union_of_disjoint]
      exact Finset.disjoint_filter_filter h.1
    | @empty D h =>
      simp only [FreeAlgebra.lift_ι_apply, RingQuot.mkAlgHom_rel R (AlgRel.empty h), map_one]
      rw [show D.legs = ∅ by simp only [legs, Bool.not_eq_eq_eq_not, Bool.not_true, h,
        Finset.filter_empty], Finset.card_empty, pow_zero, one_smul]
    | @relator r h =>
      have h0 := RingQuot.mkAlgHom_rel R (AlgRel.relator h)
      rw [map_zero] at h0 ⊢
      cases h with
      | @iso D D' hD =>
        obtain ⟨σ, hσ, hv, hlg, -⟩ := hD
        simp only [map_sub, Finsupp.linearCombination_single, one_smul,
          FreeAlgebra.lift_ι_apply] at h0 ⊢
        rw [hl hσ ?_, ← smul_sub, h0, smul_zero]
        rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
        · obtain ⟨w, r, hw⟩ := hv v; rw [hw]; rfl
        · obtain ⟨m, hm⟩ := hlg y n; rw [hm]; rfl
        · exact j.elim Fin.elim0 Fin.elim0
      | @as D D' _ hD =>
        obtain ⟨v, -, hσ⟩ := hD
        simp only [map_add, Finsupp.linearCombination_single, one_smul,
          FreeAlgebra.lift_ι_apply] at h0 ⊢
        rw [hl hσ (hsw v v 1 2), ← smul_add, h0, smul_zero]
      | @ihx D₁ D₂ D₃ _ hD =>
        obtain ⟨u, w, -, -, h₂, h₃⟩ := hD
        simp only [map_add, Finsupp.linearCombination_single, one_smul,
          FreeAlgebra.lift_ι_apply] at h0 ⊢
        have hi : ∀ e : HalfEdge (.twist 0) L, ((Equiv.swap (HalfEdge.inner u 1) (.inner u 2) *
            Equiv.swap (HalfEdge.inner u 2) (.inner w 1) : Equiv.Perm (HalfEdge (.twist 0) L))
              e).isInner = e.isInner := fun e => by
          rw [Equiv.Perm.mul_apply, hsw, hsw]
        rw [hl h₃ hi, hl h₂ hi, ← smul_add, ← smul_add, h0, smul_zero]
      | @stu S T U hS =>
        obtain ⟨v, j, -⟩ := hS
        exact j.elim Fin.elim0 Fin.elim0⟩

end JacobiAlgebra

namespace LinearChordDiagram

def reverse (D : LinearChordDiagram) : LinearChordDiagram where
  degree := D.degree
  pair i := if i < 2 * D.degree then 2 * D.degree - 1 - D.pair (2 * D.degree - 1 - i) else i
  pair_pair i := by
    by_cases hi : i < 2 * D.degree
    · have h1 := D.pair_pair (2 * D.degree - 1 - i)
      have h2 := D.pair_eq_self (2 * D.degree - 1 - i)
      have h3 := D.pair_eq_self (D.pair (2 * D.degree - 1 - i))
      rw [h1] at h3
      have hp : D.pair (2 * D.degree - 1 - i) < 2 * D.degree := by
        by_contra hc; exact absurd (h2.1 (h3.2 (by omega)).symm) (by omega)
      rw [if_pos hi, if_pos (by omega), show 2 * D.degree - 1 - (2 * D.degree - 1 -
        D.pair (2 * D.degree - 1 - i)) = D.pair (2 * D.degree - 1 - i) by omega, h1]
      omega
    · rw [if_neg hi, if_neg hi]
  pair_eq_self i := by
    by_cases hi : i < 2 * D.degree
    · have h1 := D.pair_pair (2 * D.degree - 1 - i)
      have h2 := D.pair_eq_self (2 * D.degree - 1 - i)
      have h3 := D.pair_eq_self (D.pair (2 * D.degree - 1 - i))
      rw [h1] at h3
      have hp : D.pair (2 * D.degree - 1 - i) < 2 * D.degree := by
        by_contra hc; exact absurd (h2.1 (h3.2 (by omega)).symm) (by omega)
      rw [if_pos hi]
      exact ⟨fun h => absurd (h2.1 (by omega)) (by omega), fun h => by omega⟩
    · rw [if_neg hi]; exact ⟨fun _ => by omega, fun _ => rfl⟩

def theta : LinearChordDiagram :=
  ⟨1, fun i => if i = 0 then 1 else if i = 1 then 0 else i,
    fun i => by
      rcases Nat.lt_or_ge i 2 with h | h
      · interval_cases i <;> rfl
      · simp only [show i ≠ 0 by omega, ↓reduceIte, show i ≠ 1 by omega],
    fun i => by split_ifs <;> constructor <;> intro <;> omega⟩

end LinearChordDiagram


section DefinitionObligations

namespace LinearChordDiagram


private theorem pair_lt_two_mul (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at h1
  exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)

private theorem exists_conj (D : LinearChordDiagram) (σ : Equiv.Perm ℕ)
    (hσ : ∀ i, σ i < 2 * D.degree ↔ i < 2 * D.degree) :
    ∃ E : LinearChordDiagram, E.degree = D.degree ∧ ∀ i, E.pair i = σ.symm (D.pair (σ i)) :=
  ⟨⟨D.degree, fun i => σ.symm (D.pair (σ i)), fun i => by
    simp only [Equiv.apply_symm_apply, D.pair_pair, Equiv.symm_apply_apply], fun i => by
    rw [Equiv.symm_apply_eq, D.pair_eq_self, ← not_lt, hσ, not_lt]⟩, rfl, fun _ => rfl⟩

private theorem reverse_concat (D E : LinearChordDiagram) :
    (D.concat E).reverse = E.reverse.concat D.reverse := by
  ext : 1
  · exact Nat.add_comm _ _
  · funext i
    have hD := pair_lt_two_mul D (i := 2 * D.degree - 1 - (i - 2 * E.degree))
    have hE := pair_lt_two_mul E (i := 2 * E.degree - 1 - i)
    show (if i < 2 * (D.degree + E.degree) then 2 * (D.degree + E.degree) - 1 -
        (if 2 * (D.degree + E.degree) - 1 - i < 2 * D.degree then
          D.pair (2 * (D.degree + E.degree) - 1 - i) else
          E.pair (2 * (D.degree + E.degree) - 1 - i - 2 * D.degree) + 2 * D.degree) else i) =
      if i < 2 * E.degree then
        (if i < 2 * E.degree then 2 * E.degree - 1 - E.pair (2 * E.degree - 1 - i) else i) else
        (if i - 2 * E.degree < 2 * D.degree then
          2 * D.degree - 1 - D.pair (2 * D.degree - 1 - (i - 2 * E.degree)) else
          i - 2 * E.degree) + 2 * E.degree
    by_cases h1 : i < 2 * E.degree
    · rw [if_pos (by omega), if_neg (by omega), if_pos h1, if_pos h1,
        show 2 * (D.degree + E.degree) - 1 - i - 2 * D.degree = 2 * E.degree - 1 - i by omega]
      have := hE (by omega); omega
    · by_cases h2 : i < 2 * (D.degree + E.degree)
      · rw [if_pos h2, if_pos (by omega), if_neg h1, if_pos (by omega),
          show 2 * (D.degree + E.degree) - 1 - i = 2 * D.degree - 1 - (i - 2 * E.degree) by omega]
        have := hD (by omega); omega
      · rw [if_neg h2, if_neg h1, if_neg (by omega)]; omega

private theorem reverse_empty : empty.reverse = empty := by
  ext : 1
  · rfl
  · funext i; show (if i < 2 * 0 then 2 * 0 - 1 - (2 * 0 - 1 - i) else i) = i
    exact if_neg (by omega)

private theorem IsCutShift.reverse {D E : LinearChordDiagram} (h : D.IsCutShift E) :
    E.reverse.IsCutShift D.reverse := by
  obtain ⟨hd, hrot⟩ := h
  refine ⟨hd.symm, ?_⟩
  show ∀ i < 2 * E.degree,
    (if i < 2 * D.degree then 2 * D.degree - 1 - D.pair (2 * D.degree - 1 - i) else i) =
      ((if (i + 1) % (2 * E.degree) < 2 * E.degree then 2 * E.degree - 1 -
        E.pair (2 * E.degree - 1 - (i + 1) % (2 * E.degree)) else (i + 1) % (2 * E.degree)) +
        (2 * E.degree - 1)) % (2 * E.degree)
  have hp := fun x (hx : x < 2 * D.degree) => pair_lt_two_mul D hx
  rw [hd]
  generalize 2 * D.degree = N at hrot hp ⊢
  intro i hi
  have hnext : ∀ x < N, (x + 1) % N = if x + 1 < N then x + 1 else 0 := fun x hx => by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show x + 1 = N by omega, Nat.mod_self]
  have hprev : ∀ y < N, 0 < y → (y + (N - 1)) % N = y - 1 := fun y hy h0 => by
    rw [show y + (N - 1) = y - 1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hprev0 : (0 + (N - 1)) % N = N - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  rw [if_pos hi, if_pos (Nat.mod_lt _ (by omega)),
    hrot _ (by have := Nat.mod_lt (i + 1) (show 0 < N by omega); omega)]
  have harg : (N - 1 - (i + 1) % N + 1) % N = N - 1 - i := by
    rw [hnext i hi]; split_ifs with h
    · rw [show N - 1 - (i + 1) + 1 = N - 1 - i by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [show N - 1 - 0 + 1 = N by omega, Nat.mod_self]; omega
  rw [harg]
  have hpi := hp (N - 1 - i) (by omega)
  generalize D.pair (N - 1 - i) = p at hpi ⊢
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [hprev0, show N - 1 - (N - 1) = 0 by omega, hprev0]; omega
  · rw [hprev p hpi hp0, hprev (N - 1 - (p - 1)) (by omega) (by omega)]; omega

private theorem IsFourTerm.reverse {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄) :
    IsFourTerm D₄.reverse D₃.reverse D₂.reverse D₁.reverse := by
  obtain ⟨h2, h3, h4, a, b, ha, hab, h1ab, hp2, hp3, hp4⟩ := h
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * D₁.degree := ⟨_, rfl⟩
  have hba : D₁.pair b = a := by rw [← h1ab, D₁.pair_pair]
  have haN : a < N := by
    by_contra h; have := (D₁.pair_eq_self a).2 (by omega); omega
  have hbN : b < N := by rw [← h1ab, hN]; exact pair_lt_two_mul D₁ (by omega)
  have hsw : ∀ x y z : ℕ, (z = x ∧ Equiv.swap x y z = y) ∨
      (z ≠ x ∧ z = y ∧ Equiv.swap x y z = x) ∨ (z ≠ x ∧ z ≠ y ∧ Equiv.swap x y z = z) := by
    intro x y z
    by_cases h1 : z = x
    · subst h1; exact Or.inl ⟨rfl, Equiv.swap_apply_left _ _⟩
    · by_cases h2 : z = y
      · subst h2; exact Or.inr (Or.inl ⟨h1, rfl, Equiv.swap_apply_right _ _⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2⟩)
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ i, r i = if i < N then N - 1 - i else i := ⟨_, fun _ => rfl⟩
  have hrs : ∀ i, (i < N ∧ r i = N - 1 - i) ∨ (N ≤ i ∧ r i = i) := fun i => by
    rw [hr]; split_ifs <;> omega
  have hR : ∀ D : LinearChordDiagram, D.degree = D₁.degree → ∀ i,
      D.reverse.pair i = r (D.pair (r i)) := by
    intro D hD i
    show (if i < 2 * D.degree then 2 * D.degree - 1 - D.pair (2 * D.degree - 1 - i) else i) = _
    rw [hr, hr, hD, ← hN]
    by_cases hi : i < N
    · have := pair_lt_two_mul D (i := N - 1 - i) (by omega)
      rw [if_pos hi, if_pos hi, if_pos (by omega)]
    · rw [if_neg hi, if_neg hi, (D.pair_eq_self i).2 (by omega), if_neg hi]
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ i,
      g i = if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i :=
    ⟨_, fun _ => rfl⟩
  have hgs : ∀ i, (i = b - 1 ∧ g i = a - 1) ∨ (i ≠ b - 1 ∧ a - 1 ≤ i ∧ i < b - 1 ∧ g i = i + 1) ∨
      (i ≠ b - 1 ∧ ¬ (a - 1 ≤ i ∧ i < b - 1) ∧ g i = i) := fun i => by
    rw [hg]; split_ifs <;> omega
  obtain ⟨gi, hgi⟩ : ∃ gi : ℕ → ℕ, ∀ j,
      gi j = if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j := ⟨_, fun _ => rfl⟩
  have hgis : ∀ j, (j = a - 1 ∧ gi j = b - 1) ∨ (j ≠ a - 1 ∧ a ≤ j ∧ j < b ∧ gi j = j - 1) ∨
      (j ≠ a - 1 ∧ ¬ (a ≤ j ∧ j < b) ∧ gi j = j) := fun j => by
    rw [hgi]; split_ifs <;> omega
  have hq3 : ∀ i, D₃.pair i = gi (D₁.pair (g i)) := fun i => by rw [hp3, hg, hgi]
  have hR1 := hR D₁ rfl
  have hR2 : ∀ i, D₂.reverse.pair i =
      r (Equiv.swap (a - 1) a (D₁.pair (Equiv.swap (a - 1) a (r i)))) := fun i => by
    rw [hR D₂ h2, hp2]
  have hR3 : ∀ i, D₃.reverse.pair i = r (gi (D₁.pair (g (r i)))) := fun i => by
    rw [hR D₃ h3, hq3]
  have hR4 : ∀ i, D₄.reverse.pair i = r (Equiv.swap (b - 1) b
      (gi (D₁.pair (g (Equiv.swap (b - 1) b (r i)))))) := fun i => by
    rw [hR D₄ h4, hp4, hq3]
  refine ⟨h3.trans h4.symm, h2.trans h4.symm, h4.symm, N - b, N - a, by omega, by omega, ?_,
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hR4]
    have e : g (Equiv.swap (b - 1) b (r (N - b))) = b := by
      have := hrs (N - b); have := hsw (b - 1) b (r (N - b))
      have := hgs (Equiv.swap (b - 1) b (r (N - b))); omega
    rw [e, hba]
    have := hgis a; have := hsw (b - 1) b (gi a); have := hrs (Equiv.swap (b - 1) b (gi a))
    omega
  · rw [hR3, hR4]
    have e : Equiv.swap (b - 1) b (r (Equiv.swap (N - b - 1) (N - b) i)) = r i := by
      have := hsw (N - b - 1) (N - b) i; have := hrs (Equiv.swap (N - b - 1) (N - b) i)
      have := hsw (b - 1) b (r (Equiv.swap (N - b - 1) (N - b) i)); have := hrs i; omega
    rw [e]
    generalize gi (D₁.pair (g (r i))) = x
    have := hsw (b - 1) b x; have := hrs (Equiv.swap (b - 1) b x)
    have := hsw (N - b - 1) (N - b) (r (Equiv.swap (b - 1) b x)); have := hrs x; omega
  · obtain ⟨g', hg'⟩ : ∃ g' : ℕ → ℕ, ∀ i, g' i = if i = N - a - 1 then N - b - 1 else
        if N - b - 1 ≤ i ∧ i < N - a - 1 then i + 1 else i := ⟨_, fun _ => rfl⟩
    obtain ⟨f', hf'⟩ : ∃ f' : ℕ → ℕ, ∀ j, f' j = if j = N - b - 1 then N - a - 1 else
        if N - b ≤ j ∧ j < N - a then j - 1 else j := ⟨_, fun _ => rfl⟩
    have hg's : ∀ i, (i = N - a - 1 ∧ g' i = N - b - 1) ∨
        (i ≠ N - a - 1 ∧ N - b - 1 ≤ i ∧ i < N - a - 1 ∧ g' i = i + 1) ∨
        (i ≠ N - a - 1 ∧ ¬ (N - b - 1 ≤ i ∧ i < N - a - 1) ∧ g' i = i) := fun i => by
      rw [hg']; split_ifs <;> omega
    have hf's : ∀ j, (j = N - b - 1 ∧ f' j = N - a - 1) ∨
        (j ≠ N - b - 1 ∧ N - b ≤ j ∧ j < N - a ∧ f' j = j - 1) ∨
        (j ≠ N - b - 1 ∧ ¬ (N - b ≤ j ∧ j < N - a) ∧ f' j = j) := fun j => by
      rw [hf']; split_ifs <;> omega
    beta_reduce
    rw [← hg' i, ← hf', hR2, hR4]
    have e : g (Equiv.swap (b - 1) b (r (g' i))) = Equiv.swap (a - 1) a (r i) := by
      have := hg's i; have := hrs (g' i); have := hsw (b - 1) b (r (g' i))
      have := hgs (Equiv.swap (b - 1) b (r (g' i))); have := hrs i
      have := hsw (a - 1) a (r i); omega
    rw [e]
    generalize D₁.pair (Equiv.swap (a - 1) a (r i)) = x
    have := hsw (a - 1) a x; have := hrs (Equiv.swap (a - 1) a x); have := hgis x
    have := hsw (b - 1) b (gi x); have := hrs (Equiv.swap (b - 1) b (gi x))
    have := hf's (r (Equiv.swap (b - 1) b (gi x))); omega
  · rw [hR1, hR2]
    have e : Equiv.swap (a - 1) a (r (Equiv.swap (N - a - 1) (N - a) i)) = r i := by
      have := hsw (N - a - 1) (N - a) i; have := hrs (Equiv.swap (N - a - 1) (N - a) i)
      have := hsw (a - 1) a (r (Equiv.swap (N - a - 1) (N - a) i)); have := hrs i; omega
    rw [e]
    generalize D₁.pair (r i) = x
    have := hsw (a - 1) a x; have := hrs (Equiv.swap (a - 1) a x)
    have := hsw (N - a - 1) (N - a) (r (Equiv.swap (a - 1) a x)); have := hrs x; omega

end LinearChordDiagram

namespace ChordDiagramAlgebra

variable (R : Type*) [CommRing R]


private theorem mk_concat_comm (D E : LinearChordDiagram) :
    RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R) (MonoidAlgebra.of R LinearChordDiagram
        (D.concat E)) =
      RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R) (MonoidAlgebra.of R LinearChordDiagram
          (E.concat D)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * D.degree + 2 * E.degree := ⟨_, rfl⟩
  have hG : 2 * (D.concat E).degree = N := by rw [hN]; show 2 * (D.degree + E.degree) = _; ring
  obtain ⟨s, hs⟩ : ∃ s : Equiv.Perm ℕ,
      ∀ i, s i = if i + 1 < N then i + 1 else if i + 1 = N then 0 else i :=
    ⟨⟨fun i => if i + 1 < N then i + 1 else if i + 1 = N then 0 else i,
      fun i => if i = 0 then (if 0 < N then N - 1 else 0) else if i < N then i - 1 else i,
      fun i => by dsimp only; split_ifs <;> first | omega | contradiction,
      fun i => by dsimp only; split_ifs <;> omega⟩, fun _ => rfl⟩
  have hslt : ∀ i, s i < N ↔ i < N := fun i => by rw [hs]; split_ifs <;> omega
  have hsapp : ∀ i < N, s i = (i + 1) % N := fun i hi => by
    rw [hs]; split_ifs with h1 h2
    · rw [Nat.mod_eq_of_lt h1]
    · rw [h2, Nat.mod_self]
    · omega
  have hplt : ∀ k i, (s ^ k) i < N ↔ i < N := by
    intro k; induction k with
    | zero => simp only [pow_zero, Equiv.Perm.coe_one, id_eq, implies_true]
    | succ k ih => intro i; rw [pow_succ', Equiv.Perm.mul_apply, hslt, ih]
  have hpow : ∀ i < N, ∀ k, (s ^ k) i = (i + k) % N := by
    intro i hi k; induction k with
    | zero => simp only [pow_zero, Equiv.Perm.coe_one, id_eq, add_zero, Nat.mod_eq_of_lt hi]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hsapp _ (Nat.mod_lt _ (by omega)),
        Nat.mod_add_mod, add_assoc]
  have hit : ∀ k, ∃ F : LinearChordDiagram, 2 * F.degree = N ∧
      (∀ i, F.pair i = (s ^ k).symm ((D.concat E).pair ((s ^ k) i))) ∧
      RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R) (MonoidAlgebra.of R LinearChordDiagram
          (D.concat E)) =
        RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R)
            (MonoidAlgebra.of R LinearChordDiagram F) := by
    intro k; induction k with
    | zero => exact ⟨D.concat E, hG, fun i => by rw [pow_zero]; rfl, rfl⟩
    | succ k ih =>
      obtain ⟨F, hFd, hF, hmF⟩ := ih
      obtain ⟨F', hF'd, hF'⟩ := LinearChordDiagram.exists_conj F s (by rw [hFd]; exact hslt)
      refine ⟨F', by rw [hF'd, hFd], fun i => ?_,
        hmF.trans (RingQuot.mkAlgHom_rel R
          (LinearChordDiagram.circleRel.rotate ⟨hF'd, fun i hi => ?_⟩))⟩
      · rw [hF', hF, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
      · rw [hFd] at hi ⊢
        rw [hF', Equiv.symm_apply_eq, hsapp i hi]
        have hp := LinearChordDiagram.pair_lt_two_mul F (i := (i + 1) % N)
          (by rw [hFd]; exact Nat.mod_lt _ (by omega))
        rw [hFd] at hp
        have hq : (F.pair ((i + 1) % N) + (N - 1)) % N < N := Nat.mod_lt _ (by omega)
        rw [hsapp _ hq, Nat.mod_add_mod,
          show F.pair ((i + 1) % N) + (N - 1) + 1 = F.pair ((i + 1) % N) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  obtain ⟨F, hFd, hF, hmF⟩ := hit (2 * D.degree)
  rw [hmF]
  congr 2
  ext : 1
  · show F.degree = E.degree + D.degree; omega
  · funext i
    by_cases hi : i < N
    · have hq := LinearChordDiagram.pair_lt_two_mul (E.concat D) (i := i)
        (by show i < 2 * (E.degree + D.degree); omega)
      replace hq : (E.concat D).pair i < N := by
        rw [hN]; exact lt_of_lt_of_eq hq (by show 2 * (E.degree + D.degree) = _; ring)
      rw [hF, Equiv.symm_apply_eq, hpow i hi, hpow _ hq]
      simp only [LinearChordDiagram.concat]
      by_cases hb : i < 2 * E.degree
      · have hp := LinearChordDiagram.pair_lt_two_mul E hb
        rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega), if_pos hb,
          Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel]
      · have hp := LinearChordDiagram.pair_lt_two_mul D (i := i - 2 * E.degree) (by omega)
        rw [show i + 2 * D.degree = i - 2 * E.degree + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), if_pos (by omega), if_neg hb,
          show D.pair (i - 2 * E.degree) + 2 * E.degree + 2 * D.degree =
            D.pair (i - 2 * E.degree) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [(F.pair_eq_self i).2 (by omega),
        ((E.concat D).pair_eq_self i).2 (by show 2 * (E.degree + D.degree) ≤ i; omega)]

end ChordDiagramAlgebra

end DefinitionObligations


namespace ChordDiagramAlgebra

variable (R : Type*) [CommRing R]

def IsOrientationReversal (τ : ChordDiagramAlgebra R →ₗ[R] ChordDiagramAlgebra R) : Prop :=
  ∀ D, τ (RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R)
      (MonoidAlgebra.of R LinearChordDiagram D)) =
    RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R)
        (MonoidAlgebra.of R LinearChordDiagram D.reverse)

def orientationReversal : ChordDiagramAlgebra R →ₐ[R] ChordDiagramAlgebra R :=
  RingQuot.liftAlgHom R ⟨LinearChordDiagram.liftMul R (fun D =>
    RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R)
      (MonoidAlgebra.of R LinearChordDiagram D.reverse))
    (by rw [LinearChordDiagram.reverse_empty, LinearChordDiagram.of_empty, map_one])
    (fun D E => by
      rw [LinearChordDiagram.reverse_concat, mk_concat_comm, LinearChordDiagram.of_concat,
        map_mul]),
    fun _ _ h => h.map_eq _
      (fun _ _ _ _ hF => by
        have h0 := RingQuot.mkAlgHom_rel R
          (LinearChordDiagram.circleRel.fourTerm (R := R) hF.reverse)
        rw [map_add, map_add] at h0
        simp only [LinearChordDiagram.liftMul_of]
        exact (add_comm _ _).trans (h0.symm.trans (add_comm _ _)))
      fun _ _ hr => by
        simp only [LinearChordDiagram.liftMul_of]
        exact (RingQuot.mkAlgHom_rel R (LinearChordDiagram.circleRel.rotate hr.reverse)).symm⟩

def IsSymmetric (x : ChordDiagramAlgebra R) : Prop :=
  orientationReversal R x = x

def mirror : ChordDiagramAlgebra R →ₐ[R] ChordDiagramAlgebra R :=
  RingQuot.liftAlgHom R ⟨LinearChordDiagram.liftMul R (fun D => (-1 : R) ^ D.degree •
    RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R) (MonoidAlgebra.of R LinearChordDiagram D))
    (by
      rw [show LinearChordDiagram.empty.degree = 0 from rfl, pow_zero, one_smul,
        LinearChordDiagram.of_empty, map_one])
    (fun D E => by
      rw [LinearChordDiagram.of_concat, map_mul, smul_mul_smul_comm, ← pow_add]; rfl),
    fun _ _ h => h.map_eq _
      (fun _ _ _ _ hF => by
        have h0 := RingQuot.mkAlgHom_rel R (LinearChordDiagram.circleRel.fourTerm (R := R) hF)
        obtain ⟨h2, h3, h4, -⟩ := hF
        rw [map_add, map_add] at h0
        simp only [LinearChordDiagram.liftMul_of, h2, h3, h4, ← smul_add, h0])
      fun _ _ hr => by
        simp only [LinearChordDiagram.liftMul_of, hr.1,
          RingQuot.mkAlgHom_rel R (LinearChordDiagram.circleRel.rotate (R := R) hr)]⟩

def gradedPart (n : ℕ) : Submodule R (ChordDiagramAlgebra R) :=
  Submodule.span R ((fun D => RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R)
    (MonoidAlgebra.of R LinearChordDiagram D)) '' {D | D.degree = n})

def completedMirror : (∀ n, ↥(gradedPart R n)) →ₗ[R] ∀ n, ↥(gradedPart R n) :=
  LinearMap.pi fun n => ((mirror R).toLinearMap.restrict fun x hx => by
    have h : gradedPart R n ≤ (gradedPart R n).comap (mirror R).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨D, hD, rfl⟩
      show mirror R _ ∈ gradedPart R n
      simp only [mirror, RingQuot.liftAlgHom_mkAlgHom_apply, LinearChordDiagram.liftMul_of]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hD, rfl⟩)
    exact h hx) ∘ₗ LinearMap.proj n

end ChordDiagramAlgebra
