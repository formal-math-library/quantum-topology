import Canon.Published2.JacobiDiagram.GlueLegs
import Canon.Jacobi.Contract
import Canon.Lemmas.Jacobi.GlueReach

/-!
# Tests for the gluing of legs of uni-trivalent graphs

The edges of a glued graph, its class as a contraction, the law that gluing a strut to a leg
changes nothing but its name, and two tripods glued to a theta graph.
-/

namespace Published2.JacobiDiagram.GlueLegsSanity

open Jacobi Diagram

variable {V W J L M : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq J] [DecidableEq L]
  [DecidableEq M] [Fintype J] [Fintype L] [Fintype M]

/-- Two different half-edges of the glued graph belong to one edge when a chain that follows the
edges of the graph and crosses the glued legs leads from one to the other. -/
theorem joinLegs_pair_of_reach (D : Diagram V L) {m : L → L} (hm : ∀ l, m (m l) = l)
    {x y : HalfEdge V {l : L // m l = l}} (hxy : y ≠ x)
    (h : D.Reach m (glueIncl m x) (glueIncl m y)) : (joinLegs D m hm).pair x = y := by
  have := D.finite_vertices
  refine glueIncl_injective m ?_
  rw [joinLegs, glueIncl_glue_pair]
  exact D.glueEnd_eq_of_reach hm (legMap_glueIncl m x) (legMap_glueIncl m y)
    (fun h => hxy (glueIncl_injective m h)) h

/-- An edge between two trivalent vertices stays. -/
theorem joinLegs_pair_of_pair (D : Diagram V L) {m : L → L} (hm : ∀ l, m (m l) = l)
    {p q : V × Fin 3} (h : D.pair (Sum.inl p) = Sum.inl q) :
    (joinLegs D m hm).pair (Sum.inl p) = Sum.inl q := by
  refine joinLegs_pair_of_reach D hm (fun hpq => D.pair_ne (Sum.inl p) ?_) ?_
  · rw [h, Sum.inl_injective hpq]
  · have := reach_pair D m (Sum.inl p)
    rwa [h] at this

/-- The edges that end at two glued legs become one edge. -/
theorem joinLegs_pair_of_legs (D : Diagram V L) {m : L → L} (hm : ∀ l, m (m l) = l)
    {p q : V × Fin 3} {l : L} (hl : m l ≠ l) (hp : D.pair (Sum.inl p) = Sum.inr l)
    (hq : D.pair (Sum.inl q) = Sum.inr (m l)) :
    (joinLegs D m hm).pair (Sum.inl p) = Sum.inl q := by
  refine joinLegs_pair_of_reach D hm (fun hpq => hl ?_) ?_
  · rw [Sum.inl_injective hpq, hp] at hq
    exact (Sum.inr_injective hq).symm
  · refine ((hp ▸ reach_pair D m (Sum.inl p)).trans (reach_legMap D m (Sum.inr l))).trans ?_
    have := reach_pair D m (D.pair (Sum.inl q))
    rwa [D.pair_pair, hq] at this

/-- A tripod with its first two legs glued: a loop at the vertex, and the third leg. -/
theorem joinLegs_tripod :
    (joinLegs tripod (Equiv.swap 0 1) (Equiv.swap_apply_self 0 1)).pair (Sum.inl (0, 0)) =
        Sum.inl (0, 1) ∧
      (joinLegs tripod (Equiv.swap 0 1) (Equiv.swap_apply_self 0 1)).pair (Sum.inl (0, 2)) =
        Sum.inr ⟨2, by decide⟩ := by
  decide

/-- In the class of a glued graph the legs are contracted; no circle without vertices counts. -/
theorem contract_cls (R : Type*) [CommRing R] [Fintype V] (D : Diagram V L) (m : L → L)
    (hm : ∀ l, m (m l) = l) :
    Space.contract R 1 m hm (D.cls R) = (joinLegs D m hm).cls R := by
  rw [Space.contract_cls, one_pow, one_smul]
  rfl

/-! ### Two graphs -/

/-- The edge at the shared leg `j` of the first graph and the edge at the shared leg `j` of the
second become one edge. -/
theorem glueLegs_pair_shared (D : Diagram V (J ⊕ L)) (E : Diagram W (J ⊕ M)) {j : J}
    {v : V} {w : W} {i k : Fin 3} (hv : D.pair (Sum.inl (v, i)) = Sum.inr (Sum.inl j))
    (hw : E.pair (Sum.inl (w, k)) = Sum.inr (Sum.inl j)) :
    (glueLegs D E).pair (Sum.inl (Sum.inl v, i)) = Sum.inl (Sum.inr w, k) := by
  have h := joinLegs_pair_of_legs (disjointUnion D E) (exchangeShared_involutive J L M)
    (p := (Sum.inl v, i)) (q := (Sum.inr w, k)) (l := Sum.inl (Sum.inl j)) (by simp [exchangeShared])
    ((sum_pair_inl D E (Sum.inl (v, i))).trans (by rw [hv]; rfl))
    ((sum_pair_inr D E (Sum.inl (w, k))).trans (by rw [hw]; rfl))
  rw [glueLegs, relabelLegs_pair_inl, h]
  rfl

/-- The tripod with its three legs as shared legs. -/
def sharedTripod : Diagram (Fin 1) (Fin 3 ⊕ Fin 0) :=
  tripod.relabelLegs (Equiv.sumEmpty (Fin 3) (Fin 0)).symm

/-- Two tripods glued along their three legs: the half-edge `i` at the first vertex is joined to
the half-edge `i` at the second. -/
theorem glueLegs_tripod : ∀ i : Fin 3,
    (glueLegs sharedTripod sharedTripod).pair (Sum.inl (Sum.inl 0, i)) =
      Sum.inl (Sum.inr 0, i) := by
  decide

/-! ### Struts -/

/-- The strut with one shared leg and one further leg: the two legs are joined. -/
def strut : Diagram (Fin 0) (Unit ⊕ Unit) where
  pair := Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm Unit Unit)
  pair_pair := by decide
  pair_ne := by decide

/-- The half-edges of a graph whose shared leg has got the name of the other end of a strut. -/
def strutEquiv (V L : Type*) : HalfEdge V (Unit ⊕ L) ≃ HalfEdge (V ⊕ Fin 0) (L ⊕ Unit) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.sumEmpty V (Fin 0)).symm (Equiv.refl (Fin 3)))
    (Equiv.sumComm Unit L)

/-- Gluing a strut to a leg changes nothing but the name of the leg. -/
theorem glueLegs_strut (D : Diagram V (Unit ⊕ L)) :
    glueLegs D strut = D.map (strutEquiv V L) := by
  have hm := exchangeShared_involutive Unit L Unit
  have key : ∀ z : HalfEdge V (Unit ⊕ L),
      (disjointUnion D strut).Reach (exchangeShared Unit L Unit)
        (sumEquiv V (Fin 0) (Unit ⊕ L) (Unit ⊕ Unit) (Sum.inl z))
        (glueIncl _ ((legEquiv _ (unsharedEquiv Unit L Unit)).symm (strutEquiv V L z))) := by
    rintro (⟨v, i⟩ | (u | l))
    · exact Reach.refl _ _ _
    · exact (reach_legMap _ _ _).trans (reach_pair _ _ _)
    · exact Reach.refl _ _ _
  refine Diagram.ext fun x => ?_
  obtain ⟨z, rfl⟩ := (strutEquiv V L).surjective x
  rw [map_pair_apply, glueLegs, relabelLegs, map_pair, ← Equiv.eq_symm_apply]
  refine joinLegs_pair_of_reach _ hm (fun h => D.pair_ne z ?_) ?_
  · exact (strutEquiv V L).injective ((legEquiv _ _).symm.injective h)
  · refine ((key z).symm hm).trans (Reach.trans ?_ (key (D.pair z)))
    have := reach_pair (disjointUnion D strut) (exchangeShared Unit L Unit)
      (sumEquiv V (Fin 0) (Unit ⊕ L) (Unit ⊕ Unit) (Sum.inl z))
    rwa [disjointUnion, sum_pair_inl] at this

end Published2.JacobiDiagram.GlueLegsSanity
