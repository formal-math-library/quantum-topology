import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.BarycentricCells
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.LocalWeights

/-!
# The state sum over even colours with a new vertex in each tetrahedron

The state sum is written as a sum over all even colours, admissibility being carried by the weights
of the triangles. A new vertex in each tetrahedron gives a sum over more colours, proportional to
it by the identity of the cone.

## Main definitions

* `Canon.RobertsDouble.sumZero`, `Canon.RobertsDouble.sumOne`: the sums before and after;
* `Canon.RobertsDouble.ConeIdentity`: the local identity.

## Main results

* `Canon.RobertsDouble.sum_so3AdmissibleColorings_eq_sumZero`;
* `Canon.RobertsDouble.sumOne_eq`.
-/

noncomputable section

namespace Canon.RobertsDouble

open Finset TetrahedralGluing
open scoped Classical

variable (T : TetrahedralGluing) {r : ℕ} (q : ℂˣ)

/-- The product of the weights of a family of colours. -/
def colourProd {α : Type*} [Fintype α] (c : α → Colour r) : ℂ := ∏ a, colorWeight q (c a).1

/-- The colours of the edges of a tetrahedron as a table. -/
def edgeColour (c : T.Edge → Colour r) (t : T.Tetrahedron) (a b : Fin 4) : Colour r :=
  if h : a = b then ⟨0, by simp⟩ else c (T.edge t a b h)

theorem edge_symm (t : T.Tetrahedron) (a b : Fin 4) (h : a ≠ b) :
    T.edge t a b h = T.edge t b a h.symm :=
  congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext Sym2.eq_swap))

theorem edgeColour_symm (c : T.Edge → Colour r) (t : T.Tetrahedron) (a b : Fin 4) :
    edgeColour T c t a b = edgeColour T c t b a := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [edgeColour, edgeColour, dif_neg h, dif_neg h.symm, edge_symm]

variable (r) in
/-- The weight of a face: the reciprocal trihedral coefficient. -/
def faceInv (c : T.Edge → Colour r) : T.Face → ℂ :=
  Quot.lift (fun f => triangleInv r q (c (T.faceEdge f 0)).1 (c (T.faceEdge f 1)).1
      (c (T.faceEdge f 2)).1) fun f g h => by
    obtain ⟨π, hπ⟩ := T.exists_faceEdge_partner f
    subst h
    simp only [hπ]
    exact triangleInv_perm q (fun l => (c (T.faceEdge (T.partner f) l)).1) π

variable (r) in
/-- The sum over all even colours of the edges. -/
def sumZero : ℂ :=
  ∑ c : T.Edge → Colour r, colourProd q c * (∏ F, faceInv T r q c F) *
    ∏ t, tetrahedronValue q (fun a b => (edgeColour T c t a b).1)

/-- The colours of a face are the values of `faceInv`'s triangle. -/
theorem isAdmissibleTriple_of_faceInv (c : T.Edge → Colour r) (h : ∀ F, faceInv T r q c F ≠ 0)
    (t : T.Tetrahedron) {a b d : Fin 4} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    IsAdmissibleTriple r (edgeColour T c t a b).1 (edgeColour T c t a d).1
      (edgeColour T c t b d).1 := by
  have key : ∀ i : Fin 4, IsAdmissibleTriple r (c (T.faceEdge (t, i) 0)).1
      (c (T.faceEdge (t, i) 1)).1 (c (T.faceEdge (t, i) 2)).1 :=
    fun i => isAdmissibleTriple_of_triangleInv_ne_zero (h (T.face (t, i)))
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  simp only [faceEdge_zero, faceEdge_one, faceEdge_two, faceEdge_three] at k0 k1 k2 k3
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp at hab had hbd ⊢ <;>
    simp [edgeColour, edge_symm T t 1 0, edge_symm T t 2 0, edge_symm T t 3 0, edge_symm T t 2 1,
      edge_symm T t 3 1, edge_symm T t 3 2] <;>
    simp only [IsAdmissibleTriple, Nat.even_iff] at k0 k1 k2 k3 ⊢ <;> omega

/-- **The state sum over even colours as a sum over all colours.** -/
theorem sum_so3AdmissibleColorings_eq_sumZero {M : Type*} [TopologicalSpace M]
    (T : GluedTriangulation M) :
    ∑ c ∈ T.so3AdmissibleColorings r, T.spinNetworkTerm q c =
      sumZero T.toTetrahedralGluing r q := by
  have hmem : ∀ c : T.Edge → Colour r, (fun e => (c e).1) ∈ T.so3AdmissibleColorings r ↔
      ∀ F : T.toTetrahedralGluing.Face, ∀ f, T.toTetrahedralGluing.face f = F →
        IsAdmissibleTriple r (c (T.toTetrahedralGluing.faceEdge f 0)).1
        (c (T.toTetrahedralGluing.faceEdge f 1)).1 (c (T.toTetrahedralGluing.faceEdge f 2)).1 := by
    intro c
    have hc : ∀ e, (c e).1 ≤ r - 2 ∧ Even (c e).1 := fun e => by
      have := (c e).2
      rw [Finset.mem_filter, Finset.mem_Iic] at this
      exact this
    simp only [GluedTriangulation.so3AdmissibleColorings, GluedTriangulation.admissibleColorings,
      Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
      GluedTriangulation.IsAdmissibleColoring, IsAdmissibleSextuple]
    refine ⟨fun h F f _ => ?_, fun h => ⟨⟨fun e => (hc e).1, fun e => (hc e).1, fun t => ?_⟩,
      fun e => (hc e).2⟩⟩
    · obtain ⟨t, i⟩ := f
      have := h.1.2.2 t
      fin_cases i <;>
        simp [faceEdge_zero, faceEdge_one, faceEdge_two, faceEdge_three,
          IsAdmissibleTriple, Nat.even_iff] at this ⊢ <;> omega
    · have key := fun i => h _ (t, i) rfl
      have k0 := key 0
      have k1 := key 1
      have k2 := key 2
      have k3 := key 3
      simp only [faceEdge_zero, faceEdge_one, faceEdge_two, faceEdge_three,
        IsAdmissibleTriple, Nat.even_iff] at k0 k1 k2 k3 ⊢
      omega
  have hterm : ∀ c : T.Edge → Colour r,
      colourProd q c * (∏ F, faceInv T.toTetrahedralGluing r q c F) *
        (∏ t, tetrahedronValue q (fun a b => (edgeColour T.toTetrahedralGluing c t a b).1)) =
      if (fun e => (c e).1) ∈ T.so3AdmissibleColorings r then
        T.spinNetworkTerm q (fun e => (c e).1) else 0 := by
    intro c
    split_ifs with h
    · rw [hmem] at h
      have hf : ∀ F, faceInv T.toTetrahedralGluing r q c F =
          (T.thetaWeight q (fun e => (c e).1) F)⁻¹ := by
        rintro ⟨f⟩
        exact if_pos (h _ f rfl)
      have ht : ∀ t, tetrahedronValue q (fun a b => (edgeColour T.toTetrahedralGluing c t a b).1) =
          T.tetrahedralWeight q (fun e => (c e).1) t := fun t => by
        simp [tetrahedronValue, edgeColour, GluedTriangulation.tetrahedralWeight]
      rw [GluedTriangulation.spinNetworkTerm, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      simp only [hf, ht, colourProd, GluedTriangulation.edgeWeight]
      ring
    · rw [hmem] at h
      push Not at h
      obtain ⟨F, f, rfl, hn⟩ := h
      rw [show ∏ F, faceInv T.toTetrahedralGluing r q c F = 0 from
        Finset.prod_eq_zero (Finset.mem_univ (T.toTetrahedralGluing.face f)) (if_neg hn), mul_zero,
        zero_mul]
  rw [sumZero, Finset.sum_congr rfl fun c _ => hterm c, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun c _ => fun e => (c e).1) (fun c hc => (Finset.mem_filter.1 hc).2)
    (fun c _ c' _ h => funext fun e => Subtype.ext (congrFun h e)) (fun d hd => ?_) fun _ _ => rfl
  have hd' := hd
  simp only [GluedTriangulation.so3AdmissibleColorings, GluedTriangulation.admissibleColorings,
    Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hd'
  exact ⟨fun e => ⟨d e, by simpa using ⟨hd'.1.1 e, hd'.2 e⟩⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, rfl⟩

/-- A product over the local edges. -/
theorem prod_localEdge {M : Type*} [CommMonoid M] (g : LocalEdge → M) :
    ∏ p, g p = g ⟨s(0, 1), by decide⟩ * g ⟨s(0, 2), by decide⟩ * g ⟨s(1, 2), by decide⟩ *
      g ⟨s(2, 3), by decide⟩ * g ⟨s(1, 3), by decide⟩ * g ⟨s(0, 3), by decide⟩ := by
  rw [show (univ : Finset LocalEdge) = {⟨s(0, 1), by decide⟩, ⟨s(0, 2), by decide⟩,
    ⟨s(1, 2), by decide⟩, ⟨s(2, 3), by decide⟩, ⟨s(1, 3), by decide⟩, ⟨s(0, 3), by decide⟩} by
      decide +kernel]
  rw [Finset.prod_insert (by decide +kernel), Finset.prod_insert (by decide +kernel),
    Finset.prod_insert (by decide +kernel), Finset.prod_insert (by decide +kernel),
    Finset.prod_insert (by decide +kernel), Finset.prod_singleton]
  simp only [mul_assoc]

/-- A product over the pairs `a < b`. -/
theorem prod_lt_four {M : Type*} [CommMonoid M] (g : Fin 4 → Fin 4 → M) :
    ∏ a, ∏ b ∈ univ.filter (a < ·), g a b =
      g 0 1 * g 0 2 * g 1 2 * g 2 3 * g 1 3 * g 0 3 := by
  simp [Fin.prod_univ_four, Finset.prod_filter]
  ac_rfl

variable (r) in
/-- The new vertex's triangle over an edge of a tetrahedron. -/
def edgeInv (c : T.Edge → Colour r) (x : T.Cell {1, 2} → Colour r) : T.Cell {0, 2} → ℂ :=
  Cell.lift (fun f => triangleInv r q (c (T.flagEdge f)).1 (x (T.cell {1, 2} f)).1
      (x (T.cell {1, 2} (T.move 0 f))).1) <| by
    intro j hj f
    rw [T.flagEdge_move (by revert hj; revert j; decide)]
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [move_move]
      exact triangleInv_perm q ![(c (T.flagEdge f)).1, (x (T.cell {1, 2} f)).1,
        (x (T.cell {1, 2} (T.move 0 f))).1] (Equiv.swap 1 2)
    · obtain rfl := Finset.mem_singleton.1 hj
      have h : T.move 0 (T.move 2 f) = T.move 2 (T.move 0 f) := by
        simp [move_of_ne, mul_assoc, show Equiv.swap (2 : Fin 4) 3 * Equiv.swap 0 1 =
          Equiv.swap 0 1 * Equiv.swap 2 3 by decide]
      rw [h, cell_move T (by decide), cell_move T (by decide)]

/-- The colour of the edge from the centre of a tetrahedron to a corner. -/
def centreColour (x : T.Cell {1, 2} → Colour r) (t : T.Tetrahedron) (v : Fin 4) : ℕ :=
  (x (T.cornerEquiv.symm (t, v))).1

theorem centreColour_eq (x : T.Cell {1, 2} → Colour r) (f : T.Flag) :
    (x (T.cell {1, 2} f)).1 = centreColour T x f.1 (f.2 0) := by
  rw [centreColour, ← show T.cornerEquiv (T.cell {1, 2} f) = (f.1, f.2 0) from rfl,
    Equiv.symm_apply_apply]

variable (r) in
/-- The sum after a new vertex in each tetrahedron. -/
def sumOne : ℂ :=
  ∑ c : T.Edge → Colour r, ∑ x : T.Cell {1, 2} → Colour r,
    colourProd q c * colourProd q x * (∏ F, faceInv T r q c F) * (∏ a, edgeInv T r q c x a) *
      ∏ p : T.Tetrahedron × Fin 4, tetrahedronValue q
        (coneTable (fun a b => (edgeColour T c p.1 a b).1) (centreColour T x p.1) p.2)

variable (r) in
/-- The identity for a new vertex in a tetrahedron. -/
def ConeIdentity : Prop :=
  ∀ e : Fin 4 → Fin 4 → Colour r, (∀ a b, e a b = e b a) →
    (∀ a b d, a ≠ b → a ≠ d → b ≠ d →
      IsAdmissibleTriple r (e a b).1 (e a d).1 (e b d).1) →
    so3TuraevViroEta r q ^ 2 * coneSum r q (fun a b => (e a b).1) =
      tetrahedronValue q fun a b => (e a b).1

/-- **A new vertex in each tetrahedron.** -/
theorem sumOne_eq (hcone : ConeIdentity r q) :
    so3TuraevViroEta r q ^ (2 * Fintype.card T.Tetrahedron) * sumOne T r q = sumZero T r q := by
  rw [sumOne, sumZero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hface : ∀ F, faceInv T r q c F ≠ 0
  swap
  · push Not at hface
    obtain ⟨F, hF⟩ := hface
    simp [Finset.prod_eq_zero (Finset.mem_univ F) hF]
  have hlocal : ∀ x : T.Cell {1, 2} → Colour r,
      colourProd q x * (∏ a, edgeInv T r q c x a) * (∏ p : T.Tetrahedron × Fin 4,
        tetrahedronValue q
          (coneTable (fun a b => (edgeColour T c p.1 a b).1) (centreColour T x p.1) p.2)) =
      ∏ t, (∏ v, colorWeight q (centreColour T x t v)) *
        (∏ a, ∏ b ∈ univ.filter (a < ·), triangleInv r q (edgeColour T c t a b).1
          (centreColour T x t a) (centreColour T x t b)) *
        ∏ i, tetrahedronValue q
          (coneTable (fun a b => (edgeColour T c t a b).1) (centreColour T x t) i) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Fintype.prod_prod_type _)
    · rw [colourProd, ← Fintype.prod_prod_type']
      exact Fintype.prod_equiv T.cornerEquiv _ _ fun a => by simp [centreColour]
    · have hval : ∀ t π, edgeInv T r q c x (T.cell {0, 2} (t, π)) =
          triangleInv r q (edgeColour T c t (π 0) (π 1)).1 (centreColour T x t (π 0))
            (centreColour T x t (π 1)) := fun t π => by
        have h₁ : ((T.move 0 (t, π)).1, (T.move 0 (t, π)).2 0) = (t, π 1) := by
          simp [move_of_ne]
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj h₁
        show triangleInv r q _ _ _ = _
        rw [centreColour_eq, centreColour_eq, e₁, e₂]
        simp [edgeColour, π.injective.eq_iff, flagEdge, TetrahedralGluing.edge, orderEdge]
      rw [← Fintype.prod_equiv T.tetEdgeEquiv.symm (fun p => edgeInv T r q c x
        (T.tetEdgeEquiv.symm p)) _ fun _ => rfl, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [prod_localEdge, prod_lt_four]
      have hp : ∀ (π : Equiv.Perm (Fin 4)),
          T.tetEdgeEquiv.symm (t, orderEdge π) = T.cell {0, 2} (t, π) := fun π =>
        T.cell_eq_of_orderEdge (orderEdge_edgeOrder _)
      rw [show (⟨s(0, 1), _⟩ : LocalEdge) = orderEdge 1 from rfl,
        show (⟨s(0, 2), _⟩ : LocalEdge) = orderEdge (Equiv.swap 1 2) from rfl,
        show (⟨s(1, 2), _⟩ : LocalEdge) = orderEdge (Equiv.swap 0 1 * Equiv.swap 1 2) from rfl,
        show (⟨s(2, 3), _⟩ : LocalEdge) = orderEdge (Equiv.swap 0 2 * Equiv.swap 1 3) from rfl,
        show (⟨s(1, 3), _⟩ : LocalEdge) = orderEdge (Equiv.swap 0 1 * Equiv.swap 1 3) from rfl,
        show (⟨s(0, 3), _⟩ : LocalEdge) = orderEdge (Equiv.swap 1 3) from rfl]
      simp [hp, hval, Equiv.swap_apply_def]
  have hre : ∀ g : (T.Tetrahedron → Fin 4 → Colour r) → ℂ,
      ∑ x : T.Cell {1, 2} → Colour r, g (fun t v => x (T.cornerEquiv.symm (t, v))) = ∑ x, g x :=
    fun g => Fintype.sum_equiv
      ((T.cornerEquiv.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)) _ _ fun _ => rfl
  calc so3TuraevViroEta r q ^ (2 * Fintype.card T.Tetrahedron) *
        ∑ x : T.Cell {1, 2} → Colour r, colourProd q c * colourProd q x *
          (∏ F, faceInv T r q c F) * (∏ a, edgeInv T r q c x a) *
            ∏ p : T.Tetrahedron × Fin 4, tetrahedronValue q
              (coneTable (fun a b => (edgeColour T c p.1 a b).1) (centreColour T x p.1) p.2)
      = colourProd q c * (∏ F, faceInv T r q c F) *
          ∏ t, so3TuraevViroEta r q ^ 2 * coneSum r q (fun a b => (edgeColour T c t a b).1) := by
        simp only [coneSum]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul,
          Fintype.prod_sum, ← mul_assoc _ (so3TuraevViroEta r q ^ _), mul_comm _
            (so3TuraevViroEta r q ^ _), mul_assoc]
        refine congrArg₂ _ rfl ?_
        rw [Finset.mul_sum, ← hre]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine (?_ : _ = colourProd q c * (∏ F, faceInv T r q c F) * _).trans
          (congrArg _ (hlocal x))
        ring
    _ = _ := by
        refine congrArg _ (Finset.prod_congr rfl fun t _ => ?_)
        exact hcone _ (edgeColour_symm T c t) fun a b d hab had hbd =>
          isAdmissibleTriple_of_faceInv T q c hface t hab had hbd

end Canon.RobertsDouble
