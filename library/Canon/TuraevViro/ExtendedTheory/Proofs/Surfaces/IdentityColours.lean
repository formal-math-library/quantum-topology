/-
Triangulations of the identity surface of a family of circles.
-/
import Canon.Bordism.Bend
import Canon.Lemmas.TopManifold.FinProd
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Existence

/-!
# The closure of a triangulated identity surface

A triangulation of the identity surface of `n` circles, both ends outgoing, has a colour of the
vertices in `n`, constant on edges and with connected classes, that tells the two marked vertices
over one circle from the others; with the discs its cells count two for each circle.

## Main results

* `TuraevViro.Surfaces.exists_annuliColour`: a surface homeomorphic to `n` annuli.
* `TuraevViro.Surfaces.exists_identityColour`: the bent identity surface.
-/

open Function Set Relation AbstractSimplicialComplex BordismB Oriented
open scoped Manifold unitInterval

noncomputable section

namespace TuraevViro.Surfaces

open AlgebraicTopology (eulerCharacteristic eulerCharacteristic_eq_of_homeomorph)

/-- The carrier of `n` circles is that of `n` copies of the circle, the marked points at `1`. -/
theorem exists_circlesProd : ∀ n, ∃ h : (CobBicat.as (circles n)).carrier ≃ₜ Fin n × Circle,
    ∀ j, h (markedPoint n j) = (j, 1)
  | 0 => ⟨@Homeomorph.empty _ _ _ _ (⟨fun x => (x : Empty).elim⟩)
      ⟨fun x => x.1.elim0⟩, fun j => j.elim0⟩
  | n + 1 => by
    obtain ⟨h, hh⟩ := exists_circlesProd n
    let f : Circle ⊕ (CobBicat.as (circles n)).carrier → Fin (n + 1) × Circle :=
      Sum.elim (fun x => (0, x)) fun y => ((h y).1.succ, (h y).2)
    have hf : Continuous f := (continuous_const.prodMk continuous_id).sumElim
      (((continuous_of_discreteTopology (f := (Fin.succ : Fin n → Fin (n + 1)))).comp
        h.continuous.fst).prodMk h.continuous.snd)
    have hb : Bijective f := by
      refine ⟨?_, fun ⟨j, x⟩ => ?_⟩
      · rintro (x | y) (x' | y') e <;> simp only [f, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at e
        · rw [e.2]
        · exact absurd e.1.symm (Fin.succ_ne_zero _)
        · exact absurd e.1 (Fin.succ_ne_zero _)
        · rw [h.injective (Prod.ext (Fin.succ_injective _ e.1) e.2)]
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        exacts [⟨.inl x, rfl⟩, ⟨.inr (h.symm (i, x)), by simp [f]⟩]
    have : CompactSpace (Circle ⊕ (CobBicat.as (circles n)).carrier) := inferInstance
    refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb), fun j => ?_⟩
    refine Fin.cases rfl (fun i => ?_) j
    show ((h (markedPoint n i)).1.succ, (h (markedPoint n i)).2) = (i.succ, 1)
    rw [hh]

variable {N : BordismB.ClosedOrientedManifold 1} {rev : Bool}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {ι : Type} [Fintype ι]
  {p : ι → N.carrier} {n : ℕ}

/-- **The components of a triangulated union of annuli**, and the count of the cells of its
closure. -/
theorem exists_annuliColour (T : SurfaceTriangulation rev S p)
    (e : S.carrier ≃ₜ Fin n × (Circle × I)) :
    ∃ c : Fin T.triangulation.numVertices → Fin n,
      (∀ a b, {a, b} ∈ T.triangulation.faces → c a = c b) ∧
      (∀ a b, c a = c b → ReflTransGen (fun x y => {x, y} ∈ T.triangulation.faces) a b) ∧
      (∀ j, c (T.marked j) = (e (S.outCollar (⟨0, le_rfl⟩, p j))).1) ∧
      (T.triangulation.numVertices : ℤ) -
          Nat.card T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge +
          Nat.card (T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕ ι) =
        Fintype.card ι := by
  classical
  have : T2Space S.carrier := e.symm.t2Space
  let c₀ : S.carrier → Fin n := fun x => (e x).1
  have hc₀ : Continuous c₀ := e.continuous.fst
  have hconn : ∀ j, _root_.IsPreconnected (c₀ ⁻¹' {j}) := fun j => by
    have hset : c₀ ⁻¹' {j} = range fun z : Circle × I => e.symm (j, z) := by
      ext x
      refine ⟨fun hx => ⟨(e x).2, ?_⟩, ?_⟩
      · exact e.symm_apply_eq.2 (Prod.ext (mem_singleton_iff.1 hx).symm rfl)
      · rintro ⟨z, rfl⟩
        simp [c₀]
    rw [hset]
    have : PreconnectedSpace Circle :=
      DenseRange.preconnectedSpace Circle.exp_surjective.denseRange Circle.exp.continuous
    exact isPreconnected_range (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨fun v => c₀ (T.triangulation.toHomeomorph (T.triangulation.complex.vertex v)),
    fun a b h => colour_eq_of_edge T.triangulation hc₀ h,
    fun a b h => reflTransGen_of_colour_eq T.triangulation hconn h, fun j => ?_, ?_⟩
  · refine congrArg c₀ (mem_singleton_iff.1 ((T.simplex_marked j).subset ?_))
    exact ⟨T.triangulation.complex.vertex (T.marked j), by
      rw [mem_preimage, coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self _),
      rfl⟩
  · have hχ := eulerCharacteristic_carrier T
    rw [eulerCharacteristic_eq_of_homeomorph e,
      TopManifold.eulerCharacteristic_fin_prod_circle_prod
        TopManifold.isTopologicalManifold_unitInterval n] at hχ
    have : Finite T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
      Subtype.finite
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := ι)]
    push_cast
    linarith

/-- **The components of a triangulated identity surface** of `n` circles with both ends
outgoing. -/
theorem exists_identityColour
    (T : SurfaceTriangulation rev (BordismB.cylinder (CobBicat.as (circles n))).bendIn
      (Sum.map (markedPoint n) (markedPoint n))) :
    ∃ c : Fin T.triangulation.numVertices → Fin n,
      (∀ a b, {a, b} ∈ T.triangulation.faces → c a = c b) ∧
      (∀ a b, c a = c b → ReflTransGen (fun x y => {x, y} ∈ T.triangulation.faces) a b) ∧
      (∀ j, c (T.marked j) = Sum.elim id id j) ∧
      (T.triangulation.numVertices : ℤ) -
          Nat.card T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge +
          Nat.card (T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕
            (Fin n ⊕ Fin n)) = 2 * (n : ℤ) := by
  obtain ⟨h, hh⟩ := exists_circlesProd n
  let d := BordismB.cylinderDiffeomorph (CobBicat.as (circles n))
  let e : (BordismB.cylinder (CobBicat.as (circles n))).bendIn.carrier ≃ₜ Fin n × (Circle × I) :=
    d.toHomeomorph.trans (((Homeomorph.prodComm _ _).trans (h.prodCongr (Homeomorph.refl I))).trans
      (Homeomorph.prodAssoc (Fin n) Circle I))
  obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := exists_annuliColour T e
  refine ⟨c, hc₁, hc₂, fun j => (hc₃ j).trans ?_, hc₄.trans ?_⟩
  · rcases j with j | j
    · show (h (markedPoint n j)).1 = j
      exact congrArg Prod.fst (hh j)
    · show (h (markedPoint n j)).1 = j
      exact congrArg Prod.fst (hh j)
  · simp [two_mul]

end TuraevViro.Surfaces

end
