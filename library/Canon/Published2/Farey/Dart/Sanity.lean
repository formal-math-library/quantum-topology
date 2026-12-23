import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Links2.Farey.Label
import Canon.Lemmas.Links2.Farey.Reverse
import Canon.Published2.Farey.Dart
import Canon.Published2.Farey.Edge.Sanity

/-!
# Tests for the combinatorial map of a triangulation

For an ideal triangulation of a surface the darts are the sides of its triangles, the face
permutation turns the triangles, and the reversal is an involution that fixes exactly the darts on
the boundary. When the surface has no boundary, the two permutations are those of a combinatorial
map whose faces are the triangles.

For the Farey triangulation the darts are the elements of the modular group up to their signs. The
face permutation and the reversal multiply them by a rotation of order three and a rotation of order
two, and the darts of the quotient by a subgroup correspond to its cosets.
-/

namespace Published2.FareyDartTests

open Published2.Farey FareySet FareySet.IdealTriangulation

section Upstairs

variable {C ι : Type*} [CircularOrder C] {label : Sym2 C → Option ι}

/-- The next dart starts where the dart ends, and ends at the third vertex of the triangle. -/
theorem source_next (d : Dart label) :
    (Dart.next label d).source = d.target ∧ (Dart.next label d).target = d.apex :=
  ⟨rfl, rfl⟩

/-- After three steps one is back at the same dart. -/
theorem next_next_next (d : Dart label) :
    Dart.next label (Dart.next label (Dart.next label d)) = d :=
  rfl

/-- The face permutation of the quotient is induced by the face permutation upstairs. -/
theorem faceNext_mk {G : Type*} [Group G] [MulAction G C] (d : Dart label) :
    faceNext G label (Quotient.mk _ d) = Quotient.mk _ (Dart.next label d) :=
  rfl

end Upstairs

/-- A function that does not change along a permutation is constant on its cycles. -/
theorem eq_of_sameCycle {α β : Type*} {σ : Equiv.Perm α} {f : α → β} (h : ∀ a, f (σ a) = f a)
    {a b : α} (hab : σ.SameCycle a b) : f a = f b := by
  obtain ⟨i, rfl⟩ := hab
  induction i with
  | zero => rfl
  | succ i ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, h]; exact ih
  | pred i ih =>
    rw [ih, sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ← h (σ⁻¹ _)]
    exact congrArg f (σ.apply_symm_apply _).symm

section Surface

universe u

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] [SimplyConnectedSpace E]
  {G : Type*} {C : Type u} {ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  {p : E → S} {cusp : C → Filter E} (T : IdealTriangulation G p cusp ι)

/-- The darts of an ideal triangulation are the sides of its triangles. The face permutation turns
each triangle, and the faces are the triangles. -/
theorem exists_equiv_side : ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι)
    (e : Quotient (dartSetoid G T.label) ≃ Fin n × Fin 3),
    (∀ d : Dart T.label, T.label s(d.source, d.target) =
      some (T₀.side (e (Quotient.mk _ d)).1 (e (Quotient.mk _ d)).2)) ∧
    (∀ q, e (faceNext G T.label q) = ((e q).1, (e q).2 + 1)) ∧
    ∀ q q', faceSetoid G T.label q q' ↔ (e q).1 = (e q').1 := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, -⟩ := T.exists_surface
  let f : Quotient (dartSetoid G T.label) → Fin n × Fin 3 := Quotient.lift
    (fun d => π (d.source, d.target, d.apex)) fun d d' h =>
      (h4 _ _ _ _ _ _ d.isCorner d'.isCorner).2 h
  have hf : Function.Bijective f := by
    refine ⟨fun q q' h => ?_, fun c => ?_⟩
    · induction q using Quotient.ind with
      | _ d =>
        induction q' using Quotient.ind with
        | _ d' => exact Quotient.sound ((h4 _ _ _ _ _ _ d.isCorner d'.isCorner).1 h)
    · obtain ⟨v, x, y, h, hc⟩ := h3 c
      exact ⟨Quotient.mk _ ⟨v, x, y, h⟩, hc⟩
  have hnext (q) : f (faceNext G T.label q) = ((f q).1, (f q).2 + 1) := by
    induction q using Quotient.ind with
    | _ d => exact h2 _ _ _ d.isCorner
  refine ⟨n, T₀, Equiv.ofBijective f hf, fun d => h1 _ _ _ d.isCorner, hnext, fun q q' => ?_⟩
  refine ⟨eq_of_sameCycle (f := fun q => (f q).1) fun q => by rw [hnext], fun h => ?_⟩
  change (f q).1 = (f q').1 at h
  have key : ∀ k k' : Fin 3, k' = k ∨ k' = k + 1 ∨ k' = k + 1 + 1 := by decide
  change (faceNext G T.label).SameCycle q q'
  rcases key (f q).2 (f q').2 with hk | hk | hk
  · rw [hf.1 (Prod.ext h hk.symm)]
  · rw [show q' = faceNext G T.label q from hf.1 (by rw [hnext, h, ← hk]),
      Equiv.Perm.sameCycle_apply_right]
  · rw [show q' = faceNext G T.label (faceNext G T.label q) from
      hf.1 (by rw [hnext, hnext, h, ← hk]), Equiv.Perm.sameCycle_apply_right,
      Equiv.Perm.sameCycle_apply_right]

/-- The dart that runs along the same edge in the other direction is the reversed dart. -/
theorem reverse_mk_eq {a b : Dart T.label} (h1 : b.source = a.target) (h2 : b.target = a.source) :
    reverse G T.label (Quotient.mk _ a) = Quotient.mk _ b :=
  have := T.isFareyAction
  reverse_mk T.label_smul (fun g _ _ _ => (sbtw_smul_iff g).2) T.not_crosses h1 h2

/-- Exactly the darts on the boundary are fixed by the reversal: those whose edge has no triangle on
the other side. -/
theorem reverse_mk_eq_self_iff (a : Dart T.label) :
    reverse G T.label (Quotient.mk _ a) = Quotient.mk _ a ↔
      ¬ ∃ b : Dart T.label, b.source = a.target ∧ b.target = a.source := by
  have := T.isFareyAction
  refine ⟨?_, fun h => reverse_mk_of_forall_ne T.label_smul (fun g _ _ _ => (sbtw_smul_iff g).2)
    fun b h1 h2 => h ⟨b, h1, h2⟩⟩
  rintro h ⟨b, h1, h2⟩
  rw [reverse_mk_eq T h1 h2] at h
  obtain ⟨g, hg⟩ := Quotient.exact h
  simp only [Prod.smul_mk, Prod.mk.injEq] at hg
  have hg1 : g • a.target = a.source := by rw [← h1]; exact hg.1
  have hg2 : g • a.source = a.target := by rw [← h2]; exact hg.2.1
  have hg3 : g ^ 2 = 1 := T.eq_one_of_smul_eq _ _ _ a.isCorner.ne_fst_snd
    (by rw [pow_two, mul_smul, hg2, hg1]) (by rw [pow_two, mul_smul, hg1, hg2])
  rw [T.eq_one_of_pow_eq_one g 2 two_ne_zero hg3, one_smul] at hg1
  exact a.isCorner.ne_fst_snd hg1.symm

/-- Reversing a dart twice gives the dart back. -/
theorem reverse_reverse : Function.Involutive (reverse G T.label) := by
  intro q
  induction q using Quotient.ind with
  | _ a =>
    by_cases h : ∃ b : Dart T.label, b.source = a.target ∧ b.target = a.source
    · obtain ⟨b, h1, h2⟩ := h
      rw [reverse_mk_eq T h1 h2, reverse_mk_eq T h2.symm h1.symm]
    · rw [(reverse_mk_eq_self_iff T a).2 h, (reverse_mk_eq_self_iff T a).2 h]

/-- When every edge has triangles on both sides, two darts have the same edge exactly when they are
equal or the second is the reversal of the first. -/
theorem label_eq_iff
    (h : ∀ a : Dart T.label, ∃ b : Dart T.label, b.source = a.target ∧ b.target = a.source)
    (a b : Dart T.label) : T.label s(a.source, a.target) = T.label s(b.source, b.target) ↔
      (Quotient.mk (dartSetoid G T.label) b = Quotient.mk _ a ∨
        Quotient.mk _ b = reverse G T.label (Quotient.mk _ a)) := by
  have := T.isFareyAction
  have hG (g : G) (a b c : C) : sbtw a b c → sbtw (g • a) (g • b) (g • c) := (sbtw_smul_iff g).2
  have hmk (g : G) : Quotient.mk (dartSetoid G T.label) a =
      Quotient.mk _ (Dart.smul T.label_smul hG g a) := Quotient.sound ⟨g, rfl⟩
  have hl {a b : Dart T.label} (h : Quotient.mk (dartSetoid G T.label) b = Quotient.mk _ a) :
      T.label s(a.source, a.target) = T.label s(b.source, b.target) := by
    obtain ⟨g, hg⟩ := Quotient.exact h
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    rw [← hg.1, ← hg.2.1, ← T.label_smul g s(b.source, b.target), Sym2.map_mk]
  refine ⟨fun he => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 b.isCorner.2.1
    obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i (he.trans hi) hi
    rw [Sym2.map_mk] at hg
    rcases Sym2.eq_iff.1 hg with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
    · left
      rw [hmk g, Dart.ext_of_source_of_target T.not_crosses
        (show (Dart.smul T.label_smul hG g a).source = b.source from hg1) hg2]
    · right
      rw [hmk g]
      exact (reverse_mk_eq T hg2.symm hg1.symm).symm
  · rintro (hb | hb)
    · exact hl hb
    · obtain ⟨b', h2, h3⟩ := h a
      rw [reverse_mk_eq T h2 h3] at hb
      rw [← hl hb, h2, h3, Sym2.eq_swap]

/-- On a surface without boundary, the reversal and the face permutation are those of a
combinatorial map whose faces are the triangles and whose edges are the edges of the
triangulation. -/
theorem exists_combinatorialMap
    (h : ∀ a : Dart T.label, ∃ b : Dart T.label, b.source = a.target ∧ b.target = a.source) :
    ∃ (_ : Finite (Quotient (dartSetoid G T.label))) (V : Type u)
      (M : CombinatorialMapB (Quotient (dartSetoid G T.label)) V ι
        (Quotient (faceSetoid G T.label))),
      (∀ q, M.flip q = reverse G T.label q) ∧ M.rot⁻¹ * M.flip = faceNext G T.label ∧
        (∀ q, M.face q = Quotient.mk _ q) ∧
        ∀ d : Dart T.label, T.label s(d.source, d.target) = some (M.edge (Quotient.mk _ d)) := by
  obtain ⟨n, T₀, e, h1, -⟩ := exists_equiv_side T
  let ρ : Equiv.Perm (Quotient (dartSetoid G T.label)) := (reverse_reverse T).toPerm
  let r : Equiv.Perm (Quotient (dartSetoid G T.label)) := ρ * (faceNext G T.label)⁻¹
  have hr : r⁻¹ * ρ = faceNext G T.label := by
    simp only [r, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  have hfin : Finite (Quotient (dartSetoid G T.label)) := Finite.of_equiv _ e.symm
  let M : CombinatorialMapB (Quotient (dartSetoid G T.label))
      (Quotient (Equiv.Perm.SameCycle.setoid r)) ι (Quotient (faceSetoid G T.label)) :=
    { rot := r
      flip := ρ
      vert := Quotient.mk _
      edge := fun q => T₀.side (e q).1 (e q).2
      face := Quotient.mk _
      flip_flip := reverse_reverse T
      flip_ne := fun q => by
        induction q using Quotient.ind with
        | _ a => exact fun h' => (reverse_mk_eq_self_iff T a).1 h' (h a)
      vert_surjective := Quotient.mk_surjective
      edge_surjective := fun i => by
        obtain ⟨v, x, y, hc, hi⟩ := exists_isCorner_label T.exists_label_eq
          T.label_eq_none_of_isDiag T.not_crosses T.finite_crosses T.exists_crosses T.exists_three i
        exact ⟨Quotient.mk _ ⟨v, x, y, hc⟩, Option.some_inj.1 ((h1 ⟨v, x, y, hc⟩).symm.trans hi)⟩
      face_surjective := Quotient.mk_surjective
      vert_eq_iff := fun _ _ => Quotient.eq
      edge_eq_iff := fun q q' => by
        induction q using Quotient.ind with
        | _ a =>
          induction q' using Quotient.ind with
          | _ b =>
            rw [← Option.some_inj, ← h1, ← h1]
            exact label_eq_iff T h a b
      face_eq_iff := fun _ _ => by
        rw [hr]
        exact Quotient.eq }
  exact ⟨hfin, _, M, fun _ => rfl, hr, fun _ => rfl, h1⟩

end Surface

section Modular

open FareySet.Modular FareyEdgeTests
open scoped MatrixGroups

variable (Γ : Subgroup SL(2, ℤ))

/-- The image of the dart from `∞` to `0` in the Farey triangulation under an element of the modular
group. -/
def dartOf (g : SL(2, ℤ)) : Dart (label Γ) where
  source := triangleVertex g 0
  target := triangleVertex g 1
  apex := triangleVertex g 2
  isCorner := ⟨sbtw_triangleVertex g, (isSome_label Γ _ _).2 (isEdge_triangleVertex g 0),
    (isSome_label Γ _ _).2 (isEdge_triangleVertex g 1),
    (isSome_label Γ _ _).2 (isEdge_triangleVertex g 2)⟩

/-- The edge between `∞` and `0` is turned over by the rotation `z ↦ -1 / z` of order two. -/
theorem rotation_smul : rotation • infty = ofRat 0 ∧ rotation • ofRat 0 = infty := by
  constructor
  · rw [smul_def, vec_infty]
    simp [act, rotation, ofVec]
  · rw [smul_def, vec_ofRat]
    simp [act, rotation, ofVec]

/-- The face permutation multiplies by the rotation of order three of the first triangle. -/
theorem next_dartOf (g : SL(2, ℤ)) :
    Dart.next (label Γ) (dartOf Γ g) = dartOf Γ (g * turn) := by
  ext
  · exact (triangleVertex_mul_turn g 0).symm
  · exact (triangleVertex_mul_turn g 1).symm
  · exact (triangleVertex_mul_turn g 2).symm

/-- The reversal multiplies by the rotation of order two of the first edge. -/
theorem reverse_dartOf (g : SL(2, ℤ)) :
    reverse Γ (label Γ) (Quotient.mk _ (dartOf Γ g)) =
      Quotient.mk _ (dartOf Γ (g * rotation)) := by
  refine reverse_mk (label_smul Γ)
    (fun g _ _ _ => (Modular.sbtw_smul_iff (g : SL(2, ℤ)) _ _ _).2)
    (isLabelling_label Γ).not_crosses ?_ ?_
  · exact (mul_smul g rotation _).trans (congrArg (g • ·) rotation_smul.1)
  · exact (mul_smul g rotation _).trans (congrArg (g • ·) rotation_smul.2)

/-- Every dart is the image of the dart from `∞` to `0` under an element of the modular group, which
is unique up to its sign. -/
theorem exists_dartOf_eq (d : Dart (label Γ)) :
    ∃ g : SL(2, ℤ), ∀ g' : SL(2, ℤ), dartOf Γ g' = d ↔ g' = g ∨ g' = -g := by
  obtain ⟨h, h1, h2, h3⟩ := d.isCorner
  rw [isSome_label] at h1 h2 h3
  obtain ⟨g, hg⟩ := exists_triangleVertex h h1 h2 h3
  refine ⟨g, fun g' => ?_⟩
  rw [← hg g', Dart.ext_iff]
  rfl

/-- The darts of the quotient by a subgroup of the modular group correspond to its cosets, when the
subgroup contains `-1`. -/
theorem card_dart (h : -1 ∈ Γ) :
    Nat.card (Quotient (dartSetoid Γ (label Γ))) = Γ.index := by
  let f : SL(2, ℤ) ⧸ Γ → Quotient (dartSetoid Γ (label Γ)) :=
    Quotient.lift (fun g => Quotient.mk _ (dartOf Γ g⁻¹)) fun g g' hg => by
      have hg' : g'⁻¹ * g ∈ Γ := by
        simpa using inv_mem (QuotientGroup.leftRel_apply.1 hg)
      refine Quotient.sound ⟨⟨g'⁻¹ * g, hg'⟩, ?_⟩
      have e (k : Fin 3) : (g'⁻¹ * g) • triangleVertex g⁻¹ k = triangleVertex g'⁻¹ k := by
        rw [← triangleVertex_mul, mul_inv_cancel_right]
      exact Prod.ext (e 0) (Prod.ext (e 1) (e 2))
  refine (Nat.card_eq_of_bijective f ⟨fun q q' hq => ?_, fun q => ?_⟩).symm
  · induction q using Quotient.ind with
    | _ g =>
      induction q' using Quotient.ind with
      | _ g' =>
        obtain ⟨k, hk⟩ := Quotient.exact hq
        have e : dartOf Γ (k * g⁻¹) = dartOf Γ g'⁻¹ := by
          obtain ⟨h0, h12⟩ := Prod.ext_iff.1 hk
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h12
          exact Dart.ext ((triangleVertex_mul _ _ 0).trans h0) ((triangleVertex_mul _ _ 1).trans h1)
            ((triangleVertex_mul _ _ 2).trans h2)
        obtain ⟨g₀, hg₀⟩ := exists_dartOf_eq Γ (dartOf Γ g'⁻¹)
        have e' : (k : SL(2, ℤ)) * g⁻¹ = g'⁻¹ ∨ (k : SL(2, ℤ)) * g⁻¹ = -1 * g'⁻¹ := by
          rcases (hg₀ _).1 e with h1 | h1 <;> rcases (hg₀ _).1 rfl with h2 | h2 <;>
            simp [h1, h2]
        have hk' : g'⁻¹ * g ∈ Γ := by
          rcases e' with h1 | h1
          · rw [← h1, inv_mul_cancel_right]
            exact k.2
          · rw [show g'⁻¹ = -1 * (k * g⁻¹) by rw [h1]; simp, mul_assoc, inv_mul_cancel_right]
            exact mul_mem h k.2
        exact QuotientGroup.eq.2 (by simpa using inv_mem hk')
  · induction q using Quotient.ind with
    | _ d =>
      obtain ⟨g, hg⟩ := exists_dartOf_eq Γ d
      refine ⟨(g⁻¹ : SL(2, ℤ)), congrArg (Quotient.mk _) ?_⟩
      rw [inv_inv, (hg g).2 (Or.inl rfl)]

end Modular

end Published2.FareyDartTests
