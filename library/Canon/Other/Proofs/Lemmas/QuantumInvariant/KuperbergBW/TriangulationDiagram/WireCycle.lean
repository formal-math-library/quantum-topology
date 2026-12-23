import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.StateSum.Incidence
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The wire of an edge as a cycle

Each crossing is followed along its wire by exactly one crossing. As the link of an edge is
connected, the crossings on an edge form one cycle of this permutation, so they are listed by the
integers up to a period, and by a list without repetitions in the order of the wire.

## Main definitions

* `wireStep T`: the next crossing along the wire;
* `wireCrossing T e`, `wireLength T e`: the crossings on an edge in turn, and their number;
* `wireList T e`: their list.

## Main results

* `sameCycle_wireStep_iff`: crossings are on one cycle exactly if they are on one edge;
* `isWireStep_formPerm_wireList`: the list follows the wire.
-/

noncomputable section

open Function

namespace Canon.Kuperberg

open OrderedSimplicialComplex

universe t

variable {V : Type t} [DecidableEq V] [Finite V] (T : OrientedSingularManifold V)

theorem wireHead_bijective : Bijective (wireHead T) := by
  have hinj : Injective (wireHead T) := fun p q h => by
    obtain ⟨hτ, hl⟩ := Prod.mk.inj h
    have key : ∀ r : T.Simplex 2 × Fin 3,
        -T.sign (coface T r.1 (-tailSign r.2)).1 *
            (-1) ^ ((coface T r.1 (-tailSign r.2)).2 : ℕ) = tailSign r.2 ∧
          faceSide (coface T r.1 (-tailSign r.2)).2 r.2 = (wireHead T r).2 := fun r =>
      ⟨(neg_mul _ _).trans ((congrArg Neg.neg (inducedSign_coface T r.1 _)).trans (neg_neg _)),
        rfl⟩
    have hq := key q
    rw [← hτ, show (wireHead T q).2 = (wireHead T p).2 from hl.symm] at hq
    have := (existsUnique_faceSide (-T.sign (coface T p.1 (-tailSign p.2)).1) _).unique
      (y₁ := ((coface T p.1 (-tailSign p.2)).2, p.2))
      (y₂ := ((coface T q.1 (-tailSign q.2)).2, q.2)) (key p) hq
    obtain ⟨hi, hm⟩ := Prod.mk.inj this
    refine Prod.ext ?_ hm
    rw [← coface_face T p.1 (-tailSign p.2), ← coface_face T q.1 (-tailSign q.2), hτ, hi]
  exact (Nat.bijective_iff_injective_and_card _).2
    ⟨hinj, Nat.card_congr (Equiv.ofBijective _ (wireTail_bijective T))⟩

/-- The next crossing along the wire: it leaves where the given one enters. -/
def wireStep : Equiv.Perm (T.Simplex 2 × Fin 3) :=
  (Equiv.ofBijective _ (wireHead_bijective T)).trans
    (Equiv.ofBijective _ (wireTail_bijective T)).symm

theorem wireTail_wireStep (p : T.Simplex 2 × Fin 3) :
    wireTail T (wireStep T p) = wireHead T p :=
  Equiv.ofBijective_apply_symm_apply _ (wireTail_bijective T) _

theorem isWireStep_wireStep (p : T.Simplex 2 × Fin 3) : IsWireStep T p (wireStep T p) := by
  obtain ⟨hτ, hl⟩ := Prod.mk.inj (wireTail_wireStep T p).symm
  refine ⟨_, _, _, coface_face T p.1 _, ?_, inducedSign_coface T p.1 _, ?_, hl⟩
  · rw [hτ]; exact coface_face T (wireStep T p).1 _
  · rw [hτ]; exact inducedSign_coface T (wireStep T p).1 _

theorem triangleSide_wireStep (p : T.Simplex 2 × Fin 3) :
    triangleSide (wireStep T p) = triangleSide p := by
  obtain ⟨hτ, hl⟩ := Prod.mk.inj (wireTail_wireStep T p)
  rw [← tetrahedronEdge_coface T (wireStep T p) (tailSign (wireStep T p).2), hτ, hl]
  exact tetrahedronEdge_coface T p _

/-- The six edges of a tetrahedron differ. -/
theorem tetrahedronEdge_injective (τ : T.Simplex 3) : Injective (tetrahedronEdge τ) := by
  intro l l' h
  have key : ∀ l : Fin 6, (tetrahedronEdge τ l).1 =
      ![τ.1 (![0, 0, 1, 2, 1, 0] l), τ.1 (![1, 2, 2, 3, 3, 3] l)] := fun l => by
    funext a
    fin_cases l <;> fin_cases a <;> rfl
  have h' := (key l).symm.trans ((congrArg Subtype.val h).trans (key l'))
  have h0 := τ.injective (congrFun h' 0)
  have h1 := τ.injective (congrFun h' 1)
  clear h h' key
  revert h0 h1
  revert l l'
  decide

variable {T}

/-- Two crossings on one edge whose triangles lie in one tetrahedron are on one cycle. -/
theorem sameCycle_wireStep_of_subset {p q : T.Simplex 2 × Fin 3} {τ : T.Simplex 3}
    (h : triangleSide p = triangleSide q) (hp : p.1.vertices ⊆ τ.vertices)
    (hq : q.1.vertices ⊆ τ.vertices) : (wireStep T).SameCycle p q := by
  have hface : ∀ s : T.Simplex 2, s.vertices ⊆ τ.vertices → ∃ i, τ.face i = s := fun s hs => by
    obtain ⟨v, hv, hsv⟩ : ∃ v ∈ τ.vertices, s.vertices = τ.vertices.erase v := by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (τ.vertices \ s.vertices).card = 1 by
        rw [Finset.card_sdiff_of_subset hs, Simplex.card_vertices, Simplex.card_vertices])
      have hvm : v ∈ τ.vertices \ s.vertices := hv ▸ Finset.mem_singleton_self v
      exact ⟨v, (Finset.mem_sdiff.1 hvm).1, by
        rw [← Finset.sdiff_singleton_eq_erase, ← hv, Finset.sdiff_sdiff_eq_self hs]⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨i, Simplex.eq_of_vertices_eq (by rw [Simplex.vertices_face, hsv])⟩
  set c := (Equiv.ofBijective _ (wireTail_bijective T)).symm
  set d := (Equiv.ofBijective _ (wireHead_bijective T)).symm
  have hboth : ∀ r : T.Simplex 2 × Fin 3, r.1.vertices ⊆ τ.vertices → ∃ l,
      tetrahedronEdge τ l = triangleSide r ∧ (wireStep T).SameCycle (c (τ, l)) r := fun r hr => by
    obtain ⟨i, hi⟩ := hface r.1 hr
    refine ⟨faceSide i r.2, by rw [← triangleSide_face, hi], ?_⟩
    have hval : T.inducedSign (τ, i) = tailSign r.2 ∨ T.inducedSign (τ, i) = -tailSign r.2 := by
      rcases Int.units_eq_one_or (T.inducedSign (τ, i)) with a | a <;>
        rcases Int.units_eq_one_or (tailSign r.2) with b | b <;> simp [a, b]
    rcases hval with hε | hε
    · have : c (τ, faceSide i r.2) = r := by
        rw [Equiv.symm_apply_eq]
        show _ = wireTail T r
        rw [wireTail, ← eq_coface T (q := (τ, i)) hi hε]
      rw [this]
    · have hd : wireHead T r = (τ, faceSide i r.2) := by
        rw [wireHead, ← eq_coface T (q := (τ, i)) hi hε]
      have : c (τ, faceSide i r.2) = wireStep T r := by
        rw [Equiv.symm_apply_eq]
        show _ = wireTail T _
        rw [wireTail_wireStep, hd]
      rw [this]
      exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)
  obtain ⟨l, hl, hcl⟩ := hboth p hp
  obtain ⟨l', hl', hcl'⟩ := hboth q hq
  obtain rfl := tetrahedronEdge_injective T τ (hl.trans (h.trans hl'.symm))
  exact hcl.symm.trans hcl'

theorem insert_side_eq_vertices (p : T.Simplex 2 × Fin 3) :
    insert (p.1.1 p.2) (triangleSide p).vertices = p.1.vertices := by
  rw [triangleSide_eq_face, Simplex.vertices_face]
  exact Finset.insert_erase (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem notMem_side (p : T.Simplex 2 × Fin 3) : p.1.1 p.2 ∉ (triangleSide p).vertices := by
  rw [triangleSide_eq_face, Simplex.vertices_face]
  exact Finset.notMem_erase _ _

variable (T)

/-- Crossings are on one cycle exactly if they are on one edge. -/
theorem sameCycle_wireStep_iff (p q : T.Simplex 2 × Fin 3) :
    (wireStep T).SameCycle p q ↔ triangleSide p = triangleSide q := by
  constructor
  · rintro ⟨z, rfl⟩
    induction z using Int.induction_on with
    | zero => rfl
    | succ k hk =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, triangleSide_wireStep, hk]
    | pred k hk =>
      rw [hk, ← triangleSide_wireStep T ((wireStep T ^ (-(k : ℤ) - 1)) p), ← Equiv.Perm.mul_apply,
        ← zpow_one_add, add_sub_cancel]
  intro h
  set e := triangleSide p
  set G := SimplicialComplex.linkGraph T.toAbstractSimplicialComplex e.vertices
  have hlink : ∀ r : T.Simplex 2 × Fin 3, triangleSide r = e →
      r.1.1 r.2 ∈ SimplicialComplex.linkVertices T.toAbstractSimplicialComplex e.vertices :=
    fun r hr => ⟨hr ▸ notMem_side r, hr ▸ (insert_side_eq_vertices r).symm ▸ r.1.2.2⟩
  have huniq : ∀ r r' : T.Simplex 2 × Fin 3, triangleSide r = e → triangleSide r' = e →
      r.1.1 r.2 = r'.1.1 r'.2 → r = r' := fun r r' hr hr' hv => by
    have hs : r.1 = r'.1 := Simplex.eq_of_vertices_eq (by
      rw [← insert_side_eq_vertices r, ← insert_side_eq_vertices r', hr, hr', hv])
    exact Prod.ext hs (r.1.injective (hv.trans (by rw [hs])))
  have hconn := (T.isSingularManifold.edge_link_connected e.vertices e.2.2
    e.card_vertices).preconnected
    ⟨_, hlink p rfl⟩ ⟨_, hlink q h.symm⟩
  obtain ⟨w⟩ := hconn
  suffices hw : ∀ {v v'} (_ : G.Walk v v') (r r' : T.Simplex 2 × Fin 3), triangleSide r = e →
      triangleSide r' = e → r.1.1 r.2 = v.1 → r'.1.1 r'.2 = v'.1 → (wireStep T).SameCycle r r' from
    hw w p q rfl h.symm rfl rfl
  intro v v' w
  induction w with
  | nil => exact fun r r' hr hr' h1 h2 => huniq r r' hr hr' (h1.trans h2.symm) ▸ .refl _ _
  | @cons a b c hab w ih =>
    intro r r' hr hr' h1 h2
    obtain ⟨hne, hab'⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
    have hf : insert a.1 (insert b.1 e.vertices) ∈ T.faces := hab'.elim id fun h' => by
      rwa [Finset.insert_comm] at h'
    obtain ⟨τ, hτ⟩ := exists_simplex (K := T.toOrderedSimplicialComplex) (n := 3) hf (by
      rw [Finset.card_insert_of_notMem (by simp [a.2.1, Subtype.coe_injective.ne hne]),
        Finset.card_insert_of_notMem b.2.1, e.card_vertices])
    obtain ⟨s, hs⟩ := exists_simplex (K := T.toOrderedSimplicialComplex) (n := 2) b.2.2
      (by rw [Finset.card_insert_of_notMem b.2.1, e.card_vertices])
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1
      (show b.1 ∈ s.vertices from hs ▸ Finset.mem_insert_self _ _)
    have hside : triangleSide (s, k) = e := Simplex.eq_of_vertices_eq (by
      rw [triangleSide_eq_face, Simplex.vertices_face, hk, hs, Finset.erase_insert b.2.1])
    refine Equiv.Perm.SameCycle.trans ?_ (ih (s, k) r' hside hr' hk h2)
    refine sameCycle_wireStep_of_subset (τ := τ) (hr.trans hside.symm) ?_ ?_
    · rw [← insert_side_eq_vertices r, hr, h1, hτ]
      exact Finset.insert_subset_insert _ (Finset.subset_insert _ _)
    · rw [hs, hτ]
      exact Finset.subset_insert _ _

/-- A crossing on an edge. -/
def firstCrossing (e : T.Simplex 1) : T.Simplex 2 × Fin 3 :=
  (exists_triangleSide_eq T e).choose

theorem triangleSide_firstCrossing (e : T.Simplex 1) : triangleSide (firstCrossing T e) = e :=
  (exists_triangleSide_eq T e).choose_spec

/-- The number of crossings on an edge. -/
def wireLength (e : T.Simplex 1) : ℕ :=
  minimalPeriod (wireStep T) (firstCrossing T e)

/-- The crossings on an edge in the order of its wire. -/
def wireCrossing (e : T.Simplex 1) (z : ℤ) : T.Simplex 2 × Fin 3 :=
  (wireStep T ^ z) (firstCrossing T e)

theorem wireLength_pos (e : T.Simplex 1) : 0 < wireLength T e :=
  minimalPeriod_pos_of_mem_periodicPts ((wireStep T).injective.mem_periodicPts _)

theorem wireCrossing_natCast (e : T.Simplex 1) (n : ℕ) :
    wireCrossing T e n = (wireStep T)^[n] (firstCrossing T e) := by
  rw [wireCrossing, zpow_natCast, Equiv.Perm.coe_pow]

theorem wireCrossing_succ (e : T.Simplex 1) (z : ℤ) :
    wireCrossing T e (z + 1) = wireStep T (wireCrossing T e z) := by
  rw [wireCrossing, wireCrossing, add_comm, zpow_one_add, Equiv.Perm.mul_apply]

theorem periodic_wireCrossing (e : T.Simplex 1) :
    Periodic (wireCrossing T e) (wireLength T e : ℤ) := fun z => by
  rw [wireCrossing, zpow_add, Equiv.Perm.mul_apply,
    show (wireStep T ^ (wireLength T e : ℤ)) (firstCrossing T e) = firstCrossing T e by
      rw [zpow_natCast, Equiv.Perm.coe_pow]
      exact iterate_minimalPeriod]
  rfl

theorem wireCrossing_emod (e : T.Simplex 1) (z : ℤ) :
    wireCrossing T e (z % wireLength T e) = wireCrossing T e z := by
  rw [Int.emod_def, mul_comm]
  exact (periodic_wireCrossing T e).sub_int_mul_eq _

theorem dvd_of_wireCrossing_eq {e : T.Simplex 1} {z z' : ℤ}
    (h : wireCrossing T e z = wireCrossing T e z') : (wireLength T e : ℤ) ∣ z' - z := by
  have hL : (0 : ℤ) < wireLength T e := Int.natCast_pos.2 (wireLength_pos T e)
  have h0 : (wireStep T ^ (z' - z)) (firstCrossing T e) = firstCrossing T e := by
    rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, ← wireCrossing, ← h, zpow_neg]
    exact Equiv.symm_apply_apply _ _
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (z' - z) hL.ne')
  have hlt : n < wireLength T e := by
    exact_mod_cast hn ▸ Int.emod_lt_of_pos (z' - z) hL
  have hp : (wireStep T)^[n] (firstCrossing T e) = firstCrossing T e := by
    rw [← wireCrossing_natCast, ← hn, wireCrossing_emod]
    exact h0
  refine Int.dvd_of_emod_eq_zero (hn.trans ?_)
  exact_mod_cast (IsPeriodicPt.eq_zero_of_lt_minimalPeriod hp hlt : n = 0)

/-- The crossings on an edge are those of its wire. -/
theorem exists_wireCrossing_eq (e : T.Simplex 1) (p : T.Simplex 2 × Fin 3) :
    triangleSide p = e ↔ ∃ z, wireCrossing T e z = p := by
  have h := sameCycle_wireStep_iff T (firstCrossing T e) p
  rw [triangleSide_firstCrossing] at h
  exact eq_comm.trans h.symm

/-- The list of the crossings on an edge along its wire. -/
def wireList (e : T.Simplex 1) : List (T.Simplex 2 × Fin 3) :=
  (List.range (wireLength T e)).map fun i : ℕ => wireCrossing T e i

theorem nodup_wireList (e : T.Simplex 1) : (wireList T e).Nodup := by
  refine List.nodup_range.map_on fun a ha b hb h => ?_
  have := Int.eq_zero_of_abs_lt_dvd (dvd_of_wireCrossing_eq T h) (by
    have := List.mem_range.1 ha
    have := List.mem_range.1 hb
    rw [abs_lt]
    omega)
  omega

theorem mem_wireList {e : T.Simplex 1} {p : T.Simplex 2 × Fin 3} :
    p ∈ wireList T e ↔ triangleSide p = e := by
  rw [exists_wireCrossing_eq, wireList, List.mem_map]
  refine ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨z, h⟩ => ?_⟩
  have hL : (0 : ℤ) < wireLength T e := Int.natCast_pos.2 (wireLength_pos T e)
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z hL.ne')
  refine ⟨i, List.mem_range.2 (by exact_mod_cast hi ▸ Int.emod_lt_of_pos z hL), ?_⟩
  rw [← hi, wireCrossing_emod, h]

/-- The list follows the wire. -/
theorem isWireStep_formPerm_wireList {e : T.Simplex 1} {p : T.Simplex 2 × Fin 3}
    (hp : p ∈ wireList T e) : IsWireStep T p ((wireList T e).formPerm p) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  rw [List.formPerm_apply_getElem _ (nodup_wireList T e) i hi]
  have hlen : (wireList T e).length = wireLength T e := by simp [wireList]
  simp only [wireList, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  convert isWireStep_wireStep T (wireCrossing T e i) using 1
  rw [← wireCrossing_succ]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (hlen ▸ hi)) with h | h
  · rw [show (i + 1) % wireLength T e = 0 by rw [← h, Nat.succ_eq_add_one, Nat.mod_self],
      show (i : ℤ) + 1 = 0 + (wireLength T e : ℤ) by rw [← h]; push_cast; ring,
      periodic_wireCrossing T e 0]
    rfl
  · rw [Nat.mod_eq_of_lt h]
    push_cast
    rfl

/-- The list follows the wire when the crossings are numbered. -/
theorem isWireStep_formPerm_map_wireList {α : Type*} [DecidableEq α]
    (point : α ≃ T.Simplex 2 × Fin 3) {e : T.Simplex 1} {p : α}
    (hp : p ∈ (wireList T e).map point.symm) :
    IsWireStep T (point p) (point (((wireList T e).map point.symm).formPerm p)) := by
  have hnd := nodup_wireList T e
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  have h := isWireStep_formPerm_wireList T (List.getElem_mem hi)
  rw [List.formPerm_apply_getElem _ hnd i hi] at h
  have hi' : i < ((wireList T e).map point.symm).length := by simpa using hi
  rw [show point.symm (wireList T e)[i] = ((wireList T e).map point.symm)[i] by simp,
    List.formPerm_apply_getElem _ (hnd.map point.symm.injective) i hi']
  simpa using h

theorem mem_map_wireList {α : Type*} (point : α ≃ T.Simplex 2 × Fin 3) {e : T.Simplex 1} {p : α} :
    p ∈ (wireList T e).map point.symm ↔ triangleSide (point p) = e := by
  simp [List.mem_map, mem_wireList, Equiv.symm_apply_eq]

end Canon.Kuperberg
