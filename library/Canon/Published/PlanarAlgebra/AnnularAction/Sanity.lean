import Canon.Published.PlanarAlgebra.AnnularAction
import Canon.Lemmas.PlanarAlgebra.Embedding.PrincipalGraphShape
import Canon.PlanarAlgebra.Shaded.Subfactor.Sanity

/-!
# Tests for the action of annular tangles and the standard inclusions

* The identity tangle acts by the identity, glued tangles act by the composite, isotopic tangles act
  in the same way, and the mirror image of a tangle acts on the adjoint. A closed string in a tangle
  multiplies its map by the loop value.
* In a subfactor planar algebra the standard inclusion is an injective homomorphism of unital
  star-algebras, and it multiplies the trace by the loop value.
* In the planar algebra of a graph the values of an annular tangle with one cap and of the inclusion
  are computed.
-/

namespace Published.PlanarAlgebra

open ShadedPlanar

variable {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}

/-! ### Annular tangles -/

/-- The identity tangle acts by the identity. -/
theorem annularAction_one (h : IsPlanarAlgebra O) (c : Colour) :
    annularAction h (Picture.one c) = LinearMap.id :=
  LinearMap.ext fun x => h.act_one fun _ => x

/-- A tangle glued into another one acts by the composite of the two maps. -/
theorem annularAction_glue (h : IsPlanarAlgebra O) {c d e : Colour}
    (T : Picture (fun _ : Unit => d) e) (S : Picture (fun _ : Unit => c) d) :
    annularAction h ((T.glue fun _ => S).relabel (Equiv.uniqueSigma fun _ : Unit => Unit).symm) =
      annularAction h T ∘ₗ annularAction h S :=
  LinearMap.ext fun x => (h.act_relabel (T.glue fun _ => S)
    (Equiv.uniqueSigma fun _ : Unit => Unit).symm fun _ => x).trans
      (h.act_glue T (fun _ => S) fun _ => x)

/-- Isotopic annular tangles act in the same way. -/
theorem annularAction_congr (h : IsPlanarAlgebra O) {c d : Colour}
    {T T' : Picture (fun _ : Unit => c) d} (hT : Isotopic T T') :
    annularAction h T = annularAction h T' :=
  LinearMap.ext fun x => h.isotopic hT fun _ => x

/-- The mirror image of an annular tangle, applied to the adjoint of an element, gives the
adjoint. -/
theorem annularAction_mirror (h : IsPlanarStarAlgebra O) {c d : Colour}
    (T : Picture (fun _ : Unit => c) d) (x : P c) :
    annularAction h.toIsPlanarAlgebra T.mirror (O.star x) =
      O.star (annularAction h.toIsPlanarAlgebra T x) :=
  h.act_mirror T fun _ => x

/-- A closed string in an annular tangle multiplies its map by the loop value. -/
theorem annularAction_loop (h : IsPlanarAlgebra O) {δ : ℂ} (hδ : HasLoopValue O δ) {c d : Colour}
    (T T' : Picture (fun _ : Unit => c) d) (u v : List (Slice Unit)) (p : ℕ)
    (hT' : T'.word = u ++ [Slice.min p, Slice.max p] ++ v) (hT : T.word = u ++ v) :
    annularAction h T' = δ • annularAction h T :=
  LinearMap.ext fun x => hδ T T' u v p hT' hT fun _ => x

/-- In the planar algebra of a graph, the annular tangle that joins the first two marked points of
its input disc sums over the edges at the base vertex of a loop: the loop first runs out along the
edge and comes back. -/
theorem annularAction_graph {V : Type} [Fintype V] (G : BipartiteMultigraph V) {lam : V → ℝ}
    (hlam : BipartiteMultigraph.IsSpinVector lam) (h : IsPlanarAlgebra (G.planarAlgebra lam hlam))
    (x : G.Loop (false, 2) → ℂ) (l : G.Loop (false, 1)) :
    annularAction h (⟨[Slice.disc 0 (), Slice.max 0], by decide, by decide, by decide⟩ :
        Picture (fun _ : Unit => ((false, 2) : Colour)) (false, 1)) x l =
      ∑ e : Σ w : V, Fin (G.adj l.1.1 w), (Real.sqrt (lam e.1 / lam l.1.1) : ℂ) *
        BipartiteMultigraph.extend x (l.1.1,
          ⟨l.1.1, e.1, e.2⟩ :: BipartiteMultigraph.Dart.rev ⟨l.1.1, e.1, e.2⟩ :: l.1.2) := by
  show BipartiteMultigraph.stateSum (X := fun _ : Unit => ((false, 2) : Colour)) lam (fun _ => x)
    [Slice.disc 0 (), Slice.max 0] l.1 = _
  simp only [BipartiteMultigraph.stateSum, List.foldl_cons, List.foldl_nil,
    BipartiteMultigraph.sliceStep]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hl : l.1.2.length = 2 := l.2.2.1
  simp [BipartiteMultigraph.vertexAt, hl, List.take_of_length_le, List.drop_of_length_le]

/-! ### The standard inclusion -/

/-- The inclusion adds one through strand on the right. -/
theorem inclusion_apply (h : IsPlanarAlgebra O) {s : Bool} {n : ℕ} (x : P (s, n)) :
    inclusion h s n x = O.incl x :=
  rfl

variable {δ : ℝ} (h : IsSubfactor O δ)

/-- The inclusion sends the unit to the unit. -/
theorem inclusion_unit (s : Bool) (n : ℕ) :
    inclusion h.toIsPlanarAlgebra s n (O.unit s n) = O.unit s (n + 1) :=
  ShadedPlanar.Sanity.incl_unit h s n

/-- The inclusion is multiplicative. -/
theorem inclusion_mul {n : ℕ} (x y : P (false, n)) :
    inclusion h.toIsPlanarAlgebra false n (O.mul x y) =
      O.mul (inclusion h.toIsPlanarAlgebra false n x) (inclusion h.toIsPlanarAlgebra false n y) :=
  (PlanarEmbedding.boxEquiv h (n + 1)).injective (by
    simp only [inclusion_apply, PlanarEmbedding.boxEquiv_incl, PlanarEmbedding.boxEquiv_mul,
      PlanarEmbedding.SubfactorCalculus.EndBox.addStrand_mul])

/-- The inclusion commutes with the involutions. -/
theorem inclusion_star {n : ℕ} (x : P (false, n)) :
    inclusion h.toIsPlanarAlgebra false n (O.star x) =
      O.star (inclusion h.toIsPlanarAlgebra false n x) :=
  (PlanarEmbedding.boxEquiv h (n + 1)).injective (by
    simp only [inclusion_apply, PlanarEmbedding.boxEquiv_incl, PlanarEmbedding.boxEquiv_star,
      PlanarEmbedding.SubfactorCalculus.EndBox.star_addStrand])

/-- The inclusion multiplies the trace by the loop value. -/
theorem rightTrace_inclusion {s : Bool} {n : ℕ} (x : P (s, n)) :
    O.rightTrace (inclusion h.toIsPlanarAlgebra s n x) = (δ : ℂ) * O.rightTrace x :=
  ShadedPlanar.Sanity.rightTrace_incl_shading h x

include h in
/-- The trace of zero is zero. -/
theorem rightTrace_zero_eq (s : Bool) (n : ℕ) : O.rightTrace (0 : P (s, n)) = 0 := by
  have h0 : O.act (Picture.closeRight s n) (fun _ => (0 : P (s, n))) = (0 : ℂ) • O.empty s := by
    rw [zero_smul]
    exact map_zero (annularAction h.toIsPlanarAlgebra (Picture.closeRight s n))
  rw [Operations.rightTrace, h0, ShadedPlanar.Sanity.scalar_smul_empty h]

/-- The inclusion is injective. -/
theorem inclusion_injective (n : ℕ) :
    Function.Injective (inclusion h.toIsPlanarAlgebra false n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra hne
  obtain ⟨r, hr, hrx⟩ := h.positive n x hne
  have h1 := rightTrace_inclusion h (O.mul (O.star x) x)
  have h2 : ∀ a : P (false, n + 1), O.mul a 0 = 0 := fun a =>
    (PlanarEmbedding.boxEquiv h (n + 1)).injective (by
      rw [PlanarEmbedding.boxEquiv_mul, map_zero, mul_zero])
  rw [inclusion_mul h, hx, hrx, h2, rightTrace_zero_eq h, eq_comm, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact h.pos_delta.ne' (Complex.ofReal_eq_zero.1 h1)
  · exact hr.ne' (Complex.ofReal_eq_zero.1 h1)

open Classical in
/-- In the planar algebra of a graph the new strand is inside the old one: on a loop with four edges
the value is zero unless the third edge goes back along the second one, and then it is the value of
`x` on the outer two edges, up to the weight of the two vertices. -/
theorem inclusion_graph {V : Type} [Fintype V] (G : BipartiteMultigraph V) {lam : V → ℝ}
    (hlam : BipartiteMultigraph.IsSpinVector lam) (h : IsPlanarAlgebra (G.planarAlgebra lam hlam))
    (x : G.Loop (false, 1) → ℂ) (v : V) (a b c d : G.Dart)
    (hl : G.IsLoop (false, 2) (v, [a, b, c, d])) :
    inclusion h false 1 x ⟨(v, [a, b, c, d]), hl⟩ =
      if c = b.rev then
        (Real.sqrt (lam b.dst / lam b.src) : ℂ) * BipartiteMultigraph.extend x (v, [a, d])
      else 0 := by
  show BipartiteMultigraph.stateSum (X := fun _ : Unit => ((false, 1) : Colour)) lam (fun _ => x)
    [Slice.disc 0 (), Slice.min 1] (v, [a, b, c, d]) = _
  simp [BipartiteMultigraph.stateSum, BipartiteMultigraph.sliceStep, BipartiteMultigraph.vertexAt]

end Published.PlanarAlgebra
