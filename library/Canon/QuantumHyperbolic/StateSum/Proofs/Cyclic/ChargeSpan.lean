/-
The vectors of the edges span the changes of charges modulo an odd number.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Edges
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.LinearCombination

/-!
# Changes of charges modulo an odd number

In a listed complex of tetrahedra every edge has a vector in the changes of charges, and these
vectors do not change the sums of the charges around the edges.  Modulo an odd `N` they span all
changes which keep the sums, as soon as there are as many tetrahedra as edges less vertices: the
values on edges without effect are the sums of values at the two ends, and duality bounds the
changes which keep the sums.

This is the part of Neumann's theorem on integral charges that the state sums need.

## Main definitions

* `SpineCalculus.TetComplex.edgeVector`: the change of charges by values on the edges.

## Main results

* `SpineCalculus.TetComplex.edgePairing_edgeVector`: the sums around the edges are kept.
* `SpineCalculus.TetComplex.exists_edgeVector_eq`: every change keeping the sums is an edge vector.
-/

noncomputable section

open Finset SpineCalculus.Dilogarithm
open scoped Classical

namespace SpineCalculus.TetComplex

variable (K : TetComplex) (ℓ : K.Tet → Equiv.Perm (Fin 4))

variable (N : ℕ)

/-- The change of charges given by values `l` on the edges. -/
def edgeVector (l : K.Edge → ZMod N) (t : K.Tet) (i : Fin 3) : ZMod N :=
  2 * K.listSign ℓ N t * (K.typeValue ℓ l t (i + 2) - K.typeValue ℓ l t (i + 1))

/-- The antisymmetric product of two values on edges on the face opposite to a place. -/
def faceForm {R : Type*} [CommRing R] (k l : K.Edge → R) (t : K.Tet) (j : Fin 4) : R :=
  let x := K.faceEdge ℓ t j 0 1
  let y := K.faceEdge ℓ t j 1 2
  let z := K.faceEdge ℓ t j 0 2
  k x * l y - k y * l x + (k y * l z - k z * l y) + (k z * l x - k x * l z)

variable {K ℓ N}

/-- The vector on the first type. -/
theorem edgeVector_zero (l : K.Edge → ZMod N) (t : K.Tet) : K.edgeVector ℓ N l t 0 =
    2 * K.listSign ℓ N t * (K.typeValue ℓ l t 2 - K.typeValue ℓ l t 1) := rfl

/-- The vector on the second type. -/
theorem edgeVector_one (l : K.Edge → ZMod N) (t : K.Tet) : K.edgeVector ℓ N l t 1 =
    2 * K.listSign ℓ N t * (K.typeValue ℓ l t 0 - K.typeValue ℓ l t 2) := rfl

/-- The vector on the third type. -/
theorem edgeVector_two (l : K.Edge → ZMod N) (t : K.Tet) : K.edgeVector ℓ N l t 2 =
    2 * K.listSign ℓ N t * (K.typeValue ℓ l t 1 - K.typeValue ℓ l t 0) := rfl

/-- A sign squares to `1`. -/
theorem listSign_mul_self (t : K.Tet) : K.listSign ℓ N t * K.listSign ℓ N t = 1 := by
  rw [listSign_eq, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- The edge vectors keep the sums around the edges. -/
theorem edgePairing_edgeVector (hℓ : K.IsListing ℓ)
    (k l : K.Edge → ZMod N) : K.edgePairing ℓ (K.edgeVector ℓ N k) l = 0 := by
  have h : ∀ t, ∑ i, K.edgeVector ℓ N k t i • K.typeValue ℓ l t i =
      -2 * ∑ j : Fin 4, K.listSign ℓ N t * (-1) ^ (j : ℕ) * K.faceForm ℓ k l t j := fun t => by
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, edgeVector_zero, edgeVector_one,
      edgeVector_two, typeValue_zero, typeValue_one, typeValue_two, faceForm, faceEdge,
      smul_eq_mul]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  simp only [edgePairing, h]
  rw [← mul_sum, sum_sidePlace (ℓ := ℓ), sum_eq_zero, mul_zero]
  intro f _
  simp only [faceForm, faceEdge_true hℓ _ _ _ (show (0 : Fin 3) ≠ 1 by decide),
    faceEdge_true hℓ _ _ _ (show (1 : Fin 3) ≠ 2 by decide),
    faceEdge_true hℓ _ _ _ (show (0 : Fin 3) ≠ 2 by decide), listSign_true hℓ]
  ring

section Potential

/-- Values on edges which are sums of values at their two ends, tetrahedron by tetrahedron. -/
theorem exists_endValues (hN : Odd N) (l : K.Edge → ZMod N) (t : K.Tet)
    (h : ∀ i, K.typeValue ℓ l t i = K.typeValue ℓ l t 0) :
    ∃ P : Fin 4 → ZMod N, ∀ i j, i ≠ j → l (K.listEdge ℓ t i j) = P i + P j := by
  have h2 := half_mul_two (N := N) hN
  have h1 := h 1
  have h3 := h 2
  simp only [typeValue, oppositePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h1 h3
  let a := l (K.listEdge ℓ t 0 1)
  let d := l (K.listEdge ℓ t 1 2)
  let e := l (K.listEdge ℓ t 0 2)
  let b := l (K.listEdge ℓ t 2 3)
  refine ⟨![half N * (a + e - d), half N * (a + d - e), half N * (e + d - a),
    b - half N * (e + d - a)], fun i j hij => ?_⟩
  wlog hlt : i < j generalizing i j
  · rw [listEdge, K.edge_symm, ← listEdge, this j i hij.symm
      (lt_of_le_of_ne (not_lt.1 hlt) hij.symm), add_comm]
  fin_cases i <;> fin_cases j <;> simp [Fin.lt_def, a, b, d, e] at hlt ⊢
  · linear_combination -a * h2
  · linear_combination -e * h2
  · linear_combination h1 + (d - a) * h2
  · linear_combination -d * h2
  · linear_combination h3 + (e - a) * h2

end Potential

variable [NeZero N]

/-- Values on edges without effect are given by the values at the vertices. -/
theorem card_ker_edgeVector_le (hN : Odd N) (hℓ : K.IsListing ℓ) (hcs : K.HasConnectedStars)
    (hne : ∀ v : K.Vertex, ∃ t a, K.vertex t a = v) :
    Nat.card {l : K.Edge → ZMod N // K.edgeVector ℓ N l = 0} ≤
      N ^ Fintype.card K.Vertex := by
  have h2 := half_mul_two (N := N) hN
  have hex : ∀ l : {l : K.Edge → ZMod N // K.edgeVector ℓ N l = 0}, ∀ t,
      ∃ P : Fin 4 → ZMod N, ∀ i j, i ≠ j → l.1 (K.listEdge ℓ t i j) = P i + P j := by
    intro l t
    refine exists_endValues hN l.1 t ?_
    have hs := listSign_mul_self (ℓ := ℓ) (N := N) t
    have e : ∀ i, K.typeValue ℓ l.1 t (i + 2) = K.typeValue ℓ l.1 t (i + 1) := fun i => by
      have hz : K.edgeVector ℓ N l.1 t i = 0 := by rw [l.2]; rfl
      simp only [edgeVector] at hz
      linear_combination (half N * K.listSign ℓ N t) * hz -
        (K.typeValue ℓ l.1 t (i + 2) - K.typeValue ℓ l.1 t (i + 1)) *
          (K.listSign ℓ N t * K.listSign ℓ N t * h2 + hs)
    intro i
    fin_cases i
    · rfl
    · exact (e 2).symm ▸ rfl
    · exact (e 1).symm.trans ((e 2).symm ▸ rfl) |>.trans rfl
  choose P hP using hex
  let C := fun (l : {l : K.Edge → ZMod N // K.edgeVector ℓ N l = 0}) (x : K.Tet × Fin 4) =>
    P l x.1 ((ℓ x.1).symm x.2)
  have hglue : ∀ l f m, P l (K.side (f, true)).1 ((K.sidePlace ℓ f true).succAbove m) =
      P l (K.side (f, false)).1 ((K.sidePlace ℓ f false).succAbove m) := by
    intro l f m
    have e : ∀ m n : Fin 3, m ≠ n →
        P l (K.side (f, true)).1 ((K.sidePlace ℓ f true).succAbove m) +
          P l (K.side (f, true)).1 ((K.sidePlace ℓ f true).succAbove n) =
        P l (K.side (f, false)).1 ((K.sidePlace ℓ f false).succAbove m) +
          P l (K.side (f, false)).1 ((K.sidePlace ℓ f false).succAbove n) := fun m n h => by
      simpa only [faceEdge, hP l _ _ _ (Fin.succAbove_right_injective.ne h)] using
        congrArg l.1 (faceEdge_true hℓ f m n h)
    obtain ⟨n, p, hmn, hmp, hnp⟩ : ∃ n p : Fin 3, m ≠ n ∧ m ≠ p ∧ n ≠ p :=
      ⟨m + 1, m + 2, by revert m; decide⟩
    linear_combination half N * (e m n hmn + e m p hmp - e n p hnp) -
      (P l (K.side (f, true)).1 ((K.sidePlace ℓ f true).succAbove m) -
        P l (K.side (f, false)).1 ((K.sidePlace ℓ f false).succAbove m)) * h2
  have hC : ∀ l x y, K.vertex x.1 x.2 = K.vertex y.1 y.2 → C l x = C l y := by
    intro l x y hxy
    have h := hcs x y hxy
    clear hxy
    induction h with
    | rel x y h =>
      obtain ⟨f, hx1, hx2, rfl⟩ := h
      obtain ⟨m, hm⟩ : ∃ m, (K.sidePlace ℓ f false).succAbove m = (ℓ x.1).symm x.2 :=
        Fin.exists_succAbove_eq fun h =>
          hx2 ((ℓ x.1).symm.injective (by rw [h, sidePlace, hx1]))
      simp only [C]
      rw [← hm, hx1, ← hglue]
      congr 1
      rw [eq_comm, Equiv.symm_apply_eq, ← perm_succAbove hℓ, hm, hx1, Equiv.apply_symm_apply]
    | refl x => rfl
    | symm x y h ih => exact ih.symm
    | trans x y z h h' ih ih' => exact ih.trans ih'
  choose tv av hv using hne
  let Q : {l : K.Edge → ZMod N // K.edgeVector ℓ N l = 0} → K.Vertex → ZMod N :=
    fun l v => C l (tv v, av v)
  have hQ : Function.Injective Q := fun l l' h => by
    refine Subtype.ext (funext fun e => ?_)
    obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
    have hp : ∀ c, P l t ((ℓ t).symm c) = P l' t ((ℓ t).symm c) := fun c => by
      have h1 := congrFun h (K.vertex t c)
      simp only [Q, ← hC _ (t, c) (tv _, av _) (hv _).symm] at h1
      exact h1
    have e := hP l t _ _ ((ℓ t).symm.injective.ne hab)
    have e' := hP l' t _ _ ((ℓ t).symm.injective.ne hab)
    simp only [listEdge, Equiv.apply_symm_apply, hp] at e e'
    exact e.trans e'.symm
  refine (Nat.card_le_card_of_injective Q hQ).trans_eq ?_
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]

/-- Modulo an odd `N`, a change of charges which keeps all sums around edges is an edge vector. -/
theorem exists_edgeVector_eq (hN : Odd N) (hℓ : K.IsListing ℓ) (hcs : K.HasConnectedStars)
    (hne : ∀ v : K.Vertex, ∃ t a, K.vertex t a = v)
    (hcard : Fintype.card K.Edge = Fintype.card K.Vertex + Fintype.card K.Tet)
    (δ : K.Tet → Fin 3 → ZMod N) (hδ : ∀ t, δ t 0 + δ t 1 + δ t 2 = 0)
    (hsum : ∀ l : K.Edge → ZMod N, K.edgePairing ℓ δ l = 0) :
    ∃ l, K.edgeVector ℓ N l = δ := by
  let G := K.Tet → ZMod N × ZMod N
  let w : (K.Edge → ZMod N) →+ G :=
    AddMonoidHom.mk' (fun l t => (K.edgeVector ℓ N l t 0, K.edgeVector ℓ N l t 1))
      fun l l' => by
        funext t
        refine Prod.ext ?_ ?_ <;>
          change K.edgeVector ℓ N _ t _ = K.edgeVector ℓ N _ t _ +
            K.edgeVector ℓ N _ t _ <;>
          simp only [edgeVector, typeValue, Pi.add_apply] <;> ring
  have w0 : ∀ l, w l = 0 ↔ K.edgeVector ℓ N l = 0 := fun l => by
    constructor
    · intro h
      ext t i
      have h0 : K.edgeVector ℓ N l t 0 = 0 := congrArg Prod.fst (congrFun h t)
      have h1 : K.edgeVector ℓ N l t 1 = 0 := congrArg Prod.snd (congrFun h t)
      fin_cases i
      · exact h0
      · exact h1
      · change K.edgeVector ℓ N l t 2 = 0
        rw [edgeVector_two]
        rw [edgeVector_zero] at h0
        rw [edgeVector_one] at h1
        linear_combination -(h0 + h1)
    · exact fun h =>
        funext fun t => Prod.ext (congrFun (congrFun h t) 0) (congrFun (congrFun h t) 1)
  let M := w.range
  -- the changes which keep the sums, in the first two coordinates
  let third : G → K.Tet → Fin 3 → ZMod N := fun x t => ![(x t).1, (x t).2, -(x t).1 - (x t).2]
  let keeps : Set G := {x | ∀ l : K.Edge → ZMod N, K.edgePairing ℓ (third x) l = 0}
  have hw : ∀ l, third (w l) = K.edgeVector ℓ N l := fun l => by
    ext t i
    fin_cases i
    · rfl
    · rfl
    · change -K.edgeVector ℓ N l t 0 - K.edgeVector ℓ N l t 1 =
        K.edgeVector ℓ N l t 2
      rw [edgeVector_zero, edgeVector_one, edgeVector_two]
      ring
  have hsub : (M : Set G) ⊆ keeps := by
    rintro _ ⟨l, rfl⟩ l'
    rw [hw]
    exact edgePairing_edgeVector hℓ l l'
  -- the pairing of changes
  let B : G → G →+ ZMod N := fun x => AddMonoidHom.mk'
    (fun y => ∑ t, half N * K.listSign ℓ N t * ((y t).2 * (x t).1 - (y t).1 * (x t).2))
    fun y y' => by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun t _ => by rw [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring
  have hB : ∀ x ∈ keeps, ∀ y ∈ M, B x y = 0 := by
    rintro x hx _ ⟨l, rfl⟩
    rw [← hx l]
    refine sum_congr rfl fun t _ => ?_
    have hs := listSign_mul_self (ℓ := ℓ) (N := N) t
    simp only [w, AddMonoidHom.mk'_apply, edgeVector_zero, edgeVector_one, third,
      Fin.sum_univ_three, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination ((K.typeValue ℓ l t 0 - K.typeValue ℓ l t 2) * (x t).1 -
      (K.typeValue ℓ l t 2 - K.typeValue ℓ l t 1) * (x t).2) *
      (K.listSign ℓ N t * K.listSign ℓ N t * half_mul_two hN + hs)
  have hBinj : ∀ x x' : G, (∀ y, B x y = B x' y) → x = x' := fun x x' h => by
    funext t
    have hs := listSign_mul_self (ℓ := ℓ) (N := N) t
    have h1 := h (Pi.single t (0, 1))
    have h2 := h (Pi.single t (1, 0))
    simp only [B, AddMonoidHom.mk'_apply] at h1 h2
    rw [sum_eq_single t (fun u _ hu => by simp [hu]) (by simp),
      sum_eq_single t (fun u _ hu => by simp [hu]) (by simp)] at h1 h2
    simp at h1 h2
    have h3 := half_mul_two (N := N) hN
    refine Prod.ext ?_ ?_
    · linear_combination (2 * K.listSign ℓ N t) * h1 - ((x t).1 - (x' t).1) *
        (K.listSign ℓ N t * K.listSign ℓ N t * h3 + hs)
    · linear_combination (2 * K.listSign ℓ N t) * h2 - ((x t).2 - (x' t).2) *
        (K.listSign ℓ N t * K.listSign ℓ N t * h3 + hs)
  let Ψ : keeps → AddChar (G ⧸ M) ℂ := fun x =>
    (ZMod.stdAddChar : AddChar (ZMod N) ℂ).compAddMonoidHom
      (QuotientAddGroup.lift M (B x.1) fun y hy => hB x.1 x.2 y hy)
  have hΨ : Function.Injective Ψ := fun x x' h => Subtype.ext <| hBinj _ _ fun y =>
    ZMod.injective_stdAddChar (DFunLike.congr_fun h (QuotientAddGroup.mk y))
  have hker : Nat.card w.ker ≤ N ^ Fintype.card K.Vertex := by
    refine le_trans (le_of_eq ?_) (card_ker_edgeVector_le hN hℓ hcs hne)
    exact Nat.card_congr (Equiv.subtypeEquivRight fun l => by rw [AddMonoidHom.mem_ker, w0])
  have hE : N ^ Fintype.card K.Edge = Nat.card w.ker * Nat.card M := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange w).toEquiv, mul_comm,
      ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card]
  have hM : N ^ Fintype.card K.Tet ≤ Nat.card M := by
    rw [hcard, pow_add] at hE
    exact Nat.le_of_mul_le_mul_left (hE.le.trans (Nat.mul_le_mul_right _ hker))
      (pow_pos (Nat.pos_of_ne_zero (NeZero.ne N)) (Fintype.card K.Vertex))
  have hG : N ^ Fintype.card K.Tet * N ^ Fintype.card K.Tet = Nat.card M * Nat.card (G ⧸ M) := by
    rw [mul_comm (Nat.card M), ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup,
      Nat.card_fun, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card, ← mul_pow]
  have hQ : Nat.card keeps ≤ Nat.card (G ⧸ M) := by
    have := Fintype.ofFinite (G ⧸ M)
    refine (Nat.card_le_card_of_injective Ψ hΨ).trans_eq ?_
    rw [Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]
  have hle : Nat.card keeps ≤ Nat.card M := by
    have hpos : 0 < N ^ Fintype.card K.Tet := pow_pos (Nat.pos_of_ne_zero (NeZero.ne N)) _
    have : N ^ Fintype.card K.Tet * Nat.card (G ⧸ M) ≤
        N ^ Fintype.card K.Tet * N ^ Fintype.card K.Tet :=
      hG ▸ Nat.mul_le_mul_right _ hM
    exact hQ.trans ((Nat.le_of_mul_le_mul_left this hpos).trans hM)
  have hEq : (M : Set G) = keeps := Set.eq_of_subset_of_ncard_le hsub (by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact hle) (Set.toFinite _)
  have hmem : (fun t => (δ t 0, δ t 1)) ∈ keeps := fun l => by
    refine Eq.trans ?_ (hsum l)
    congr 1
    ext t i
    fin_cases i <;> simp [third]
    linear_combination -(hδ t)
  rw [← hEq] at hmem
  obtain ⟨l, hl⟩ := hmem
  refine ⟨l, ?_⟩
  rw [← hw, hl]
  ext t i
  fin_cases i <;> simp [third]
  linear_combination -(hδ t)

end SpineCalculus.TetComplex
