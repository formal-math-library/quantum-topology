import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ColourProbes
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeElimination
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeShapeColours
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeVertex

/-!
# Probes from charts

With charts for probes on a graph, colourings of one shape among the high points tell apart graphs
among the low points, one for each state of the graph at a level.

## Main statements

* `Canon.Skein.SkeinColours.exists_probes`: the probes.
* `Canon.Skein.GraphModel.hasColourProbes`: every graph model has probes.
-/

noncomputable section

open Set Function TensorProduct
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein

open RibbonSkeinModule (classOver)

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set M}
  {R : Type w} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]
  [MonoidalPreadditive V] [MonoidalLinear R V]
  {K : Type*} [Field K] [Algebra R K]

namespace SkeinColours

variable (C : SkeinColours V R) (P : ProbeCharts o endPoint low)

variable [Fintype Vertex] [Fintype Edge]

open Classical in
/-- For each level there are loops of linearly bounded level whose combination, with morphisms
dual at the vertices, has the class of a scalar times the empty graph at equal states and none at
different ones. -/
theorem exists_state_pairing (hinj : Injective (algebraMap R K)) :
    ∃ c : ℕ, ∀ N, ∃ (m : ℕ) (W : Fin m → V) (f : ∀ j, W j ⟶ W j) (w : Fin m → R)
      (φ : ∀ (s : C.State P.ends N) v,
        𝟙_ V ⟶ C.lineObject (C.probeLine P (fun e => (s.1 e : C.Colour)) v))
      (ψ : ∀ (s : C.State P.ends N) v,
        C.lineObject (C.probeLine P (fun e => (s.1 e : C.Colour)) v) ⟶ 𝟙_ V),
      (∀ j, C.lvl (W j) ≤ c * (N + 1)) ∧
      ∀ s, ∃ z : K, z ≠ 0 ∧ ∀ t, ∑ g : Edge → Fin m, (∏ e, algebraMap R K (w (g e))) •
          classOver o R K
              ((C.loopBoxes P (fun e => (t.1 e : C.Colour)) (fun e => (s.1 e : C.Colour))
            (fun e => ⟨W (g e), f (g e)⟩) (φ s) (ψ t)).graph (.cutEdges endPoint ∅)) =
        if s = t then z • classOver o R K (ClosedEmbeddedRibbonGraph.empty V (CouponColour V) I M)
        else 0 := by
  choose Ψ Φ κ hκ hΨ _ hΦ using fun l => C.exists_vertexBasis l
  choose r hr hvtx using C.exists_vertex_relation (K := K) (P := P)
  obtain ⟨c, hc⟩ := C.exists_band_relation
  refine ⟨c, fun N => ?_⟩
  obtain ⟨m, W, f, w, hW, hne, heq⟩ := hc N
  choose z hz0 hz using heq
  refine ⟨m, W, f, w, fun s v => Φ (C.probeLine P (fun e => (s.1 e : C.Colour)) v) (s.2 v),
    fun t v => Ψ (C.probeLine P (fun e => (t.1 e : C.Colour)) v) (t.2 v), hW, fun s => ?_⟩
  have hprod : ∀ {ι : Type} [Fintype ι] (a : ι → R), (∀ i, a i ≠ 0) →
      ∏ i, algebraMap R K (a i) ≠ 0 := fun a ha =>
    Finset.prod_ne_zero_iff.2 fun i _ h => ha i (hinj (h.trans (map_zero _).symm))
  refine ⟨(∏ e, algebraMap R K (z _ (s.1 e).2)) * ∏ v, algebraMap R K
      (r (fun e => (s.1 e : C.Colour)) v * κ (C.probeLine P (fun e => (s.1 e : C.Colour)) v)),
    mul_ne_zero (hprod _ fun e => hz0 _ _) (hprod _ fun v => mul_ne_zero (hr _ v) (hκ _)),
    fun t => ?_⟩
  obtain ⟨cs, js⟩ := s
  obtain ⟨ct, jt⟩ := t
  rw [C.sum_classOver_allLoop _ _ _ _
    (z := fun e => if (ct e : C.Colour) = cs e then z _ (cs e).2 else 0) fun e => ?_]
  swap
  · by_cases he : (ct e : C.Colour) = cs e
    · rw [if_pos he, he]
      simpa [closePair, startPair] using hz _ (cs e).2
    · rw [if_neg he, zero_smul]
      exact hne _ (ct e).2 _ (cs e).2 he
  by_cases hcol : ct = cs
  swap
  · obtain ⟨e, he⟩ := Function.ne_iff.1 hcol
    rw [if_neg fun h => hcol (congrArg Sigma.fst h).symm, Finset.prod_eq_zero (Finset.mem_univ e)
      (by rw [if_neg fun h => he (Subtype.ext h), map_zero]), zero_smul]
  subst hcol
  simp only [if_pos]
  let x : Edge → C.Colour := fun e => (ct e : C.Colour)
  rw [classOver_cutAll _ (fun v => algebraMap R K
      (r x v * if jt v = js v then κ (C.probeLine P x v) else 0)) fun v S hv => ?_]
  swap
  · refine hvtx x v _ _ _ _ (hΨ _ _) _ ?_ S hv
    rw [hΦ, ite_smul, zero_smul]
  by_cases hj : jt = js
  · subst hj
    simp only [↓reduceIte, smul_smul, x]
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 hj
    rw [if_neg fun h => hj (eq_of_heq (Sigma.mk.inj h).2).symm,
      Finset.prod_eq_zero (Finset.mem_univ v)
          (by rw [if_neg hv, mul_zero, map_zero]), zero_smul, smul_zero]

open Classical in
/-- Colourings of the shape among the high points tell apart as many graphs among the low points
as there are states. -/
theorem exists_probes (hinj : Injective (algebraMap R K)) :
    ∃ (n : ℕ) (Y : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) I M)
      (hY : Disjoint Y.1.image low) (c : ℕ), ∀ N,
      ∃ (b : Fin (graphStateCount R C.proj C.colours P.ends N) →
          ClosedEmbeddedRibbonGraph V (CouponColour V) I M)
        (hb : ∀ t, (b t).1.image ⊆ low),
      ∀ s, ∃ (m : ℕ) (l : Fin m → ClosedEmbeddedRibbonGraph V (CouponColour V) I M)
        (hl : ∀ i, Y.IsColouring C.lvl (c * (N + 1)) (l i)) (a : Fin m → K), ∀ t,
          ∑ i, a i • classOver o R K
              ((l i).union (b t) ((hl i).image_eq ▸ hY.mono_right (hb t))) =
            if s = t then classOver o R K (ClosedEmbeddedRibbonGraph.empty V (CouponColour V) I M)
            else 0 := by
  obtain ⟨c, hc⟩ := C.exists_state_pairing P hinj
  refine ⟨_, P.probeShape, P.disjoint_image_probeShape, c + 1, fun N => ?_⟩
  obtain ⟨m, W, f, w, φ, ψ, hW, hpair⟩ := hc N
  let σ : Fin (graphStateCount R C.proj C.colours P.ends N) ≃ C.State P.ends N :=
    (finCongr (C.card_state P.ends N).symm).trans (Finite.equivFin (C.State P.ends N)).symm
  let x : C.State P.ends N → Edge → C.Colour := fun s e => (s.1 e : C.Colour)
  let B₀ : C.State P.ends N → ProbeBoxes P V (CouponColour V) := fun t =>
    C.loopBoxes P (x t) (x t) (fun _ => trivialLoop V) (φ t) (ψ t)
  refine ⟨fun i => (B₀ (σ i)).lowGraph, fun i => (B₀ (σ i)).image_lowGraph_subset, fun i => ?_⟩
  choose l hl hlg using fun g : Edge → Fin m =>
    C.exists_isColouring_highGraph (x (σ i)) (fun e => ⟨W (g e), f (g e)⟩) (φ (σ i))
      (N := (c + 1) * (N + 1))
      (fun e => (C.lvl_obj N _ ((σ i).1 e).2).trans (by nlinarith))
      (fun e => (hW (g e)).trans (Nat.mul_le_mul_right _ (Nat.le_succ c)))
  obtain ⟨z, hz, hz'⟩ := hpair (σ i)
  let ε : Fin (Nat.card (Edge → Fin m)) ≃ (Edge → Fin m) := (Finite.equivFin _).symm
  refine ⟨_, fun k => l (ε k), fun k => hl (ε k),
    fun k => z⁻¹ * ∏ e, algebraMap R K (w (ε k e)), fun t => ?_⟩
  rw [Fintype.sum_equiv ε _ (fun g => (z⁻¹ * ∏ e, algebraMap R K (w (g e))) • classOver o R K
    ((C.loopBoxes P (x (σ t)) (x (σ i)) (fun e => ⟨W (g e), f (g e)⟩) (φ (σ i)) (ψ (σ t))).graph
      (.cutEdges endPoint ∅))) fun k => by
        refine congrArg (_ • ·) ?_
        exact C.classOver_union_eq (hlg (ε k) (x (σ t)) (ψ (σ t))) _]
  simp only [mul_smul, ← Finset.smul_sum, x]
  erw [hz' (σ t)]
  simp only [σ.injective.eq_iff]
  split_ifs
  · rw [inv_smul_smul₀ hz]
  · exact smul_zero _

end SkeinColours

/-- A graph model has probes for the colours of every ribbon category linear over a Noetherian
domain, with coefficients in a field that contains the domain. -/
theorem GraphModel.hasColourProbes [T2Space M] (Γ : GraphModel o) (C : SkeinColours V R)
    (hinj : Injective (algebraMap R K)) : Γ.HasColourProbes K C := by
  classical
  exact Γ.hasColourProbes_of_probeCharts K C fun _ P => C.exists_probes P hinj

end Canon.Skein

end
