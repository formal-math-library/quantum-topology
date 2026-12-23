import Canon.Lemmas.FurtherNotions.KnotTriangulations.EdgeWeight
import Canon.Lemmas.QuantumTeichmuller.Admissible.Operations
import Canon.Lemmas.QuantumTeichmuller.DisjointWeight
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.DisjointUnion
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Gluing
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Nondegenerate
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Edges
import Canon.QuantumTeichmuller.LeveledMoves
import Canon.QuantumTeichmuller.LeveledMoves.Witnesses.MoveEdges
import Canon.QuantumTeichmuller.OrderedTriangulation.Sanity
import Canon.QuantumTeichmuller.PartitionFunction
import Canon.QuantumTeichmuller.TeichmullerTQFT

/-!
# Tests of the moves on leveled shaped triangulations

Opposite orientation, disjoint union and gluing, under which levels add and weights of edges that
are identified add, on the examples of Andersen and Kashaev, with the outgoing and incoming faces
of their boundaries; gauge
transformations of a tetrahedron, of the tetrahedron with one identification and of the
figure-eight knot complement, with the bijections of boundary faces that they induce; and the
bipyramid of their pentagon identity, with its level, which drops by a third of the constant of
that identity for every shape, its faces and a tetrahedron outside it, and the one image of each of
its balanced shapes; and 3-2 moves in larger triangulations, which keep the weights of all edges but
one, commute with gluings, and depend on how the faces of the bipyramid are glued.
-/

noncomputable section

open TuraevViro
open scoped ComplexConjugate

namespace QuantumTeichmuller.OrderedTriangulation

variable {X Y : OrderedTriangulation}

/-! ## Opposite orientation, disjoint union, gluing -/

/-- The opposite orientation flips every side from outgoing to incoming, keeps the gluings and
the weights, and is an involution. -/
theorem reverse_values (X : OrderedTriangulation) (α : X.Shape) :
    (∀ s, X.reverse.sideSign s = -X.sideSign s) ∧ X.reverse.partner = X.partner ∧
      X.reverse.reverse = X ∧ (∀ t, α.reverse.angle t = α.angle t) ∧
      ∀ t s, α.reverse.weight (X.reverse.edge t s) = α.weight (X.edge t s) := by
  refine ⟨fun s => ?_, rfl, ?_, fun t => rfl, fun t s => rfl⟩
  · show (-1) ^ (s.2 : ℕ) * -X.sign s.1 = -((-1) ^ (s.2 : ℕ) * X.sign s.1)
    exact mul_neg _ _
  · obtain ⟨T, sign, partner, hp, hs⟩ := X
    simp [reverse]

/-- The partition function of the opposite triangulation is the complex conjugate one. -/
theorem partitionFunction_reverse {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : X.IsAdmissible) (α : X.Shape) (φ ψ : SchwartzMap (X.BoundaryFace → ℝ) ℂ)
    (h : ∀ x, ψ x = conj (φ x)) :
    α.reverse.partitionFunction b φ = conj (α.partitionFunction b ψ) :=
  Shape.partitionFunction_reverse_of_isNondegenerate hQ hb hX.isNondegenerate α φ ψ h

/-- In a disjoint union the signs, gluings and angles are those of the summands, and the faces of
the boundary those of the two boundaries. -/
theorem disjointUnion_values (α : X.Shape) (β : Y.Shape) (t : X.Tet) (u : Y.Tet) (i : Fin 4) :
    (X.disjointUnion Y).sign (.inl t) = X.sign t ∧ (X.disjointUnion Y).sign (.inr u) = Y.sign u ∧
      (X.disjointUnion Y).partner (.inl t, i) =
        (.inl (X.partner (t, i)).1, (X.partner (t, i)).2) ∧
      (X.disjointUnion Y).partner (.inr u, i) =
        (.inr (Y.partner (u, i)).1, (Y.partner (u, i)).2) ∧
      (α.disjointUnion β).angle (.inl t) = α.angle t ∧
      (α.disjointUnion β).angle (.inr u) = β.angle u :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The weight of an edge of a summand is the one in that summand. -/
theorem disjointUnion_weight (α : X.Shape) (β : Y.Shape) :
    (∀ t s, (α.disjointUnion β).weight ((X.disjointUnion Y).edge (.inl t) s) =
      α.weight (X.edge t s)) ∧
    ∀ t s, (α.disjointUnion β).weight ((X.disjointUnion Y).edge (.inr t) s) =
      β.weight (Y.edge t s) :=
  ⟨α.weight_disjointUnion_inl β, α.weight_disjointUnion_inr β⟩

/-- The bijection of the boundary faces sends a face to the same face of its summand. -/
theorem boundaryFaceSum_apply (s : X.BoundaryFace) (s' : Y.BoundaryFace) :
    (boundaryFaceSum X Y (.inl s)).1 = (.inl s.1.1, s.1.2) ∧
      (boundaryFaceSum X Y (.inr s')).1 = (.inr s'.1.1, s'.1.2) :=
  ⟨rfl, rfl⟩

/-- The bijection of the boundary faces respects the division of the boundary into outgoing and
incoming faces. -/
theorem boundaryFaceSum_sideSign (s : X.BoundaryFace ⊕ Y.BoundaryFace) :
    (X.disjointUnion Y).sideSign (boundaryFaceSum X Y s).1 =
      Sum.elim (fun a => X.sideSign a.1) (fun b => Y.sideSign b.1) s := by
  rcases s with a | b <;> rfl

/-- Of a positive and a negative tetrahedron the outgoing faces are those opposite to the vertices
`0`, `2` of the first and `1`, `3` of the second. -/
theorem boundaryFaceSum_outgoing :
    let P := tetrahedron 1
    let N := tetrahedron (-1)
    ∀ i : Fin 4,
      (((P.disjointUnion N).sideSign (boundaryFaceSum P N (.inl ⟨(0, i), rfl⟩)).1 = 1) ↔
        i = 0 ∨ i = 2) ∧
      (((P.disjointUnion N).sideSign (boundaryFaceSum P N (.inr ⟨(0, i), rfl⟩)).1 = 1) ↔
        i = 1 ∨ i = 3) := by
  intro P N i
  rw [boundaryFaceSum_sideSign, boundaryFaceSum_sideSign]
  revert i
  decide

/-- Two tetrahedra alone have eight faces in the boundary, four outgoing. -/
theorem disjointUnion_tetrahedra :
    Nat.card ((tetrahedron 1).disjointUnion (tetrahedron (-1))).BoundaryFace = 8 := by
  rw [← Nat.card_congr (boundaryFaceSum _ _), Nat.card_sum,
    (tetrahedron_values 1 (regularShape _)).1]

/-- Gluing the first two sides of a tetrahedron is a gluing, and is not one backwards. -/
theorem oneGluing_isGluing :
    ∃ h : (regularShape (tetrahedron 1)).IsGluing (regularShape oneGluing) (Equiv.refl (Fin 1)),
      (∀ s : oneGluing.BoundaryFace, (h.boundaryFace s).1 = s.1) ∧
      ¬ (regularShape oneGluing).IsGluing (regularShape (tetrahedron 1)) (Equiv.refl (Fin 1)) ∧
      ¬ (regularShape (tetrahedron (-1))).IsGluing (regularShape oneGluing)
        (Equiv.refl (Fin 1)) :=
  ⟨⟨fun t => ⟨by obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0; rfl, rfl⟩,
    fun s hs => absurd rfl hs⟩, fun s => rfl,
    fun h => absurd (h.2 (0, 0) (by decide)) (by decide),
    fun h => absurd (h.1 (0 : Fin 1)).1 (by decide)⟩

/-- The figure-eight knot complement is glued from a positive and a negative tetrahedron, and
the shapes must agree. -/
theorem figureEight_isGluing :
    ((regularShape (tetrahedron 1)).disjointUnion (regularShape (tetrahedron (-1)))).IsGluing
        (regularShape figureEight) finSumFinEquiv := by
  refine ⟨?_, ?_⟩
  · rintro (t | t) <;> obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0 <;>
      exact ⟨rfl, rfl⟩
  · rintro ⟨t | t, i⟩ h <;> exact absurd rfl h

/-- A face in the boundary of a gluing comes from one that is outgoing exactly if it is. -/
theorem isGluing_boundaryFace_sideSign {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet}
    (h : α.IsGluing β e) (s : Y.BoundaryFace) :
    X.sideSign (h.boundaryFace s).1 = Y.sideSign s.1 := by
  show (-1) ^ (s.1.2 : ℕ) * X.sign (e.symm s.1.1) = (-1) ^ (s.1.2 : ℕ) * Y.sign s.1.1
  rw [← (h.1 (e.symm s.1.1)).1, e.apply_symm_apply]

/-- The boundary of a gluing goes one-to-one onto the sides of the pieces that the gluing leaves
unglued. -/
theorem isGluing_boundaryFace_range {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet}
    (h : α.IsGluing β e) :
    Function.Injective h.boundaryFace ∧
      Set.range h.boundaryFace =
        {s : X.BoundaryFace | Y.partner (e s.1.1, s.1.2) = (e s.1.1, s.1.2)} := by
  refine ⟨fun a b hab => ?_, Set.ext fun s => ⟨?_, fun hs => ?_⟩⟩
  · have h' := congrArg (fun s : X.BoundaryFace => (e s.1.1, s.1.2)) hab
    simp only [Shape.IsGluing.boundaryFace, Equiv.apply_symm_apply] at h'
    exact Subtype.ext h'
  · rintro ⟨a, rfl⟩
    simpa [Shape.IsGluing.boundaryFace] using a.2
  · exact ⟨⟨(e s.1.1, s.1.2), hs⟩, Subtype.ext (by simp [Shape.IsGluing.boundaryFace])⟩

/-- Of the four faces of a tetrahedron the gluing of its first two leaves the other two. -/
theorem oneGluing_boundaryFace_range :
    ∀ h : (regularShape (tetrahedron 1)).IsGluing (regularShape oneGluing) (Equiv.refl (Fin 1)),
      ∀ s, s ∈ Set.range h.boundaryFace ↔ s.1.2 = 2 ∨ s.1.2 = 3 := by
  intro h s
  rw [(isGluing_boundaryFace_range h).2]
  revert s
  decide

/-- A gluing keeps the angles. -/
theorem isGluing_angle {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e)
    (t : X.Tet) : β.angle (e t) = α.angle t :=
  (h.1 t).2

/-- Edges of the pieces that have been identified stay identified in a gluing. -/
theorem isGluing_edge {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e)
    {t t' : X.Tet} {s s' : TetEdge} (hs : X.edge t s = X.edge t' s') :
    Y.edge (e t) s = Y.edge (e t') s' := by
  refine congrArg (Quot.lift (fun x : X.Tet × TetEdge => Y.edge (e x.1) x.2) ?_) hs
  rintro x y ⟨i, j, k, hp, hu, hx, hy⟩
  have h2 := h.2 (x.1, i) hp
  refine edge_eq_of_glue (e x.1) (e y.1) x.2 y.2 i j k ?_ ?_ hx ?_
  · rw [h2]
    intro he
    exact hp (Prod.ext (e.injective (congrArg Prod.fst he)) (congrArg Prod.snd he :))
  · rw [h2, hu]
  · rw [h2]
    exact hy

/-- Gluing composes the dihedral angles: the weight of an edge of the result is the sum of the
weights of the edges of the pieces that are glued into it. -/
theorem isGluing_weight {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e) :
    ∃ f : X.Edge → Y.Edge, (∀ t s, f (X.edge t s) = Y.edge (e t) s) ∧
      ∀ d, β.weight d = open Classical in ∑ c, if f c = d then α.weight c else 0 := by
  classical
  let f : X.Edge → Y.Edge :=
    Quot.lift (fun x : X.Tet × TetEdge => Y.edge (e x.1) x.2) fun x y hxy =>
      isGluing_edge h (Quot.sound hxy)
  refine ⟨f, fun _ _ => rfl, fun d => ?_⟩
  simp only [Shape.weight]
  rw [← (Equiv.prodCongrLeft fun _ => e).sum_comp]
  have key : ∀ c : X.Edge, ∀ g : X.Tet × TetEdge → ℝ,
      (if f c = d then ∑ x, g x else 0) = ∑ x, if f c = d then g x else 0 := fun c g => by
    split <;> simp
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (X.edge x.1 x.2) (fun c _ hc => ?_)
    (fun hx => absurd (Finset.mem_univ _) hx)]
  · simp [f, edge, (h.1 x.1).2, Equiv.prodCongrLeft]
    exact if_congr Iff.rfl (if_pos rfl).symm rfl
  · simp [Ne.symm hc]

/-- The gluings can be made one after another: a gluing of a gluing is a gluing, and no gluing
at all is one too. -/
theorem isGluing_trans {Z : OrderedTriangulation} {α : X.Shape} {β : Y.Shape} {γ : Z.Shape}
    {e : X.Tet ≃ Y.Tet} {e' : Y.Tet ≃ Z.Tet} (h : α.IsGluing β e) (h' : β.IsGluing γ e') :
    α.IsGluing α (Equiv.refl _) ∧ α.IsGluing γ (e.trans e') := by
  refine ⟨⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun t => ?_, fun s hs => ?_⟩
  · exact ⟨(h'.1 (e t)).1.trans (h.1 t).1, (h'.1 (e t)).2.trans (h.1 t).2⟩
  · have h2 := h.2 s hs
    have hY : Y.partner (e s.1, s.2) ≠ (e s.1, s.2) := by
      rw [h2]
      intro he
      exact hs (Prod.ext (e.injective (congrArg Prod.fst he)) (congrArg Prod.snd he :))
    show Z.partner (e' (e s.1), s.2) = _
    rw [h'.2 _ hY, h2]
    rfl

/-- The complement of the trefoil is the composition of two positive tetrahedra of arbitrary
shapes along all four pairs of faces: its two edges have the weights `γ₁ + γ₂` and
`4π - (γ₁ + γ₂)`, `γ` the angle at `03`.  It is no gluing of a positive and a negative
tetrahedron. -/
theorem trefoil_isGluing (α β : (tetrahedron 1).Shape) :
    (∃ γ : trefoil.Shape, (α.disjointUnion β).IsGluing γ finSumFinEquiv ∧ trefoil.IsClosed ∧
      γ.weight (trefoil.edge 0 e03) = α.angle 0 2 + β.angle 0 2 ∧
      γ.weight (trefoil.edge 0 e01) = 4 * Real.pi - (α.angle 0 2 + β.angle 0 2)) ∧
    ∀ (δ : (tetrahedron (-1)).Shape) (γ : trefoil.Shape)
      (e : ((tetrahedron 1).disjointUnion (tetrahedron (-1))).Tet ≃ trefoil.Tet),
      ¬ (α.disjointUnion δ).IsGluing γ e := by
  classical
  refine ⟨?_, fun δ γ e h => ?_⟩
  · let γ : trefoil.Shape := ⟨![α.angle 0, β.angle 0],
      fun t j => by fin_cases t <;> [exact α.angle_pos 0 j; exact β.angle_pos 0 j],
      fun t => by fin_cases t <;> [exact α.sum_angle 0; exact β.sum_angle 0]⟩
    refine ⟨γ, ⟨?_, ?_⟩, by unfold IsClosed; decide, ?_, ?_⟩
    · rintro (t | t) <;> obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0 <;>
        exact ⟨rfl, rfl⟩
    · rintro ⟨t | t, i⟩ hs <;> exact absurd rfl hs
    all_goals
      have ha := α.sum_angle 0
      have hb := β.sum_angle 0
      rw [Fin.sum_univ_three] at ha hb
      simp +decide [γ, Shape.weight, Fintype.sum_prod_type, Fin.sum_univ_two, sum_six,
        trefoil_edge_eq_iff, trefoilClass, index01, index02, index03, index12, index13, index23]
    linarith
  · have h1 := (h.1 (.inr 0)).1
    have hs : ∀ t : trefoil.Tet, trefoil.sign t = 1 := by decide
    rw [hs] at h1
    exact absurd h1 (by decide)

/-- Disjoint tetrahedra can be glued to a triangulation with empty boundary. -/
theorem exists_isGluing_isClosed :
    ∃ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (e : X.Tet ≃ Y.Tet),
      α.IsGluing β e ∧ Nonempty X.Tet ∧ (∀ s, X.partner s = s) ∧ Y.IsClosed := by
  obtain ⟨⟨γ, h, hc, -, -⟩, -⟩ :=
    trefoil_isGluing (regularShape (tetrahedron 1)) (regularShape (tetrahedron 1))
  exact ⟨_, _, _, γ, _, h, ⟨Sum.inl (0 : Fin 1)⟩, by rintro ⟨t | t, i⟩ <;> rfl, hc⟩

/-- The H-triangulation of the trefoil is reached from a tetrahedron by two elementary gluings,
and not through the gluing of the first two sides, which it does not keep. -/
theorem trefoilH_isGluing :
    (regularShape (tetrahedron 1)).IsGluing (regularShape halfTrefoilH) (Equiv.refl (Fin 1)) ∧
    (regularShape halfTrefoilH).IsGluing (regularShape trefoilH) (Equiv.refl (Fin 1)) ∧
    ¬ (regularShape oneGluing).IsGluing (regularShape trefoilH) (Equiv.refl (Fin 1)) ∧
    ¬ (regularShape trefoilH).IsGluing (regularShape halfTrefoilH) (Equiv.refl (Fin 1)) :=
  ⟨⟨fun t => ⟨by obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0; rfl, rfl⟩,
      fun s hs => absurd rfl hs⟩,
    ⟨fun t => ⟨by obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0; rfl, rfl⟩,
      fun s => by revert s; decide⟩,
    fun h => absurd (h.2 ((0 : Fin 1), 0) (by decide)) (by decide),
    fun h => absurd (h.2 ((0 : Fin 1), 1) (by decide)) (by decide)⟩

/-- The partition function takes a disjoint union to the product of those of the summands. -/
theorem partitionFunction_disjointUnion {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : X.IsAdmissible) (hY : Y.IsAdmissible) (α : X.Shape) (β : Y.Shape)
    (φ : SchwartzMap (X.BoundaryFace → ℝ) ℂ) (ψ : SchwartzMap (Y.BoundaryFace → ℝ) ℂ)
    (χ : SchwartzMap ((X.disjointUnion Y).BoundaryFace → ℝ) ℂ)
    (h : ∀ z, χ z = φ (fun s => z (boundaryFaceSum X Y (.inl s))) *
      ψ (fun s => z (boundaryFaceSum X Y (.inr s)))) :
    (α.disjointUnion β).partitionFunction b χ =
      α.partitionFunction b φ * β.partitionFunction b ψ :=
  Shape.partitionFunction_disjointUnion_of_isNondegenerate hQ hb hX.isNondegenerate
    hY.isNondegenerate α β φ ψ χ h

/-- The partition function of a gluing is the integral of that of the pieces over the identified
variables: the limit of its pairings with Gaussians of their differences shrinking to `δ`. -/
theorem partitionFunction_gluing {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : X.IsAdmissible) (hY : Y.IsAdmissible) {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet}
    (h : α.IsGluing β e)
    (φ : SchwartzMap (Y.BoundaryFace → ℝ) ℂ) (ψ : ℕ → SchwartzMap (X.BoundaryFace → ℝ) ℂ)
    (hψ : ∀ n x, ψ n x = φ (fun s => x (h.boundaryFace s)) *
      open Classical in
      ∏ s : X.BoundaryFace, ∏ s' : X.BoundaryFace,
        if s ≠ s' ∧ X.sideSign s.1 = 1 ∧
            Y.partner (e s.1.1, s.1.2) = (e s'.1.1, s'.1.2)
        then (((n + 1 : ℝ) * Real.exp
          (-Real.pi * (((n + 1) * (x s - x s')) ^ 2 + (x s / (n + 1)) ^ 2)) : ℝ) : ℂ)
        else 1) :
    Filter.Tendsto (fun n => α.partitionFunction b (ψ n)) Filter.atTop
      (nhds (β.partitionFunction b φ)) :=
  h.tendsto_partitionFunction_of_isNondegenerate hQ hb hX.isNondegenerate hY.isNondegenerate φ ψ hψ

/-- Composition of leveled triangulations adds the levels: a gluing of the disjoint union of
`(α, ℓ)` and `(β, ℓ')`, at the level `ℓ + ℓ'`, has as value the integral of the product of the two
values over the identified variables. -/
theorem leveledPartitionFunction_composition {b : ℂ} {Q : ℝ} (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) {Z : OrderedTriangulation} (hX : X.IsAdmissible) (hY : Y.IsAdmissible)
    (hZ : Z.IsAdmissible) {α : X.Shape} {β : Y.Shape} {γ : Z.Shape}
    {e : (X.disjointUnion Y).Tet ≃ Z.Tet} (h : (α.disjointUnion β).IsGluing γ e) (ℓ ℓ' : ℝ) :
    (∀ (φ : SchwartzMap (X.BoundaryFace → ℝ) ℂ) (ψ : SchwartzMap (Y.BoundaryFace → ℝ) ℂ)
      (χ : SchwartzMap ((X.disjointUnion Y).BoundaryFace → ℝ) ℂ),
      (∀ z, χ z = φ (fun s => z (boundaryFaceSum X Y (.inl s))) *
        ψ (fun s => z (boundaryFaceSum X Y (.inr s)))) →
      leveledPartitionFunction b (α.disjointUnion β) (ℓ + ℓ') χ =
        leveledPartitionFunction b α ℓ φ * leveledPartitionFunction b β ℓ' ψ) ∧
    ∀ (φ : SchwartzMap (Z.BoundaryFace → ℝ) ℂ)
      (ψ : ℕ → SchwartzMap ((X.disjointUnion Y).BoundaryFace → ℝ) ℂ),
      (∀ n x, ψ n x = φ (fun s => x (h.boundaryFace s)) *
        open Classical in
        ∏ s : (X.disjointUnion Y).BoundaryFace, ∏ s' : (X.disjointUnion Y).BoundaryFace,
          if s ≠ s' ∧ (X.disjointUnion Y).sideSign s.1 = 1 ∧
              Z.partner (e s.1.1, s.1.2) = (e s'.1.1, s'.1.2)
          then (((n + 1 : ℝ) * Real.exp
            (-Real.pi * (((n + 1) * (x s - x s')) ^ 2 + (x s / (n + 1)) ^ 2)) : ℝ) : ℂ)
          else 1) →
      Filter.Tendsto (fun n => leveledPartitionFunction b (α.disjointUnion β) (ℓ + ℓ') (ψ n))
        Filter.atTop (nhds (leveledPartitionFunction b γ (ℓ + ℓ') φ)) := by
  refine ⟨fun φ ψ χ hχ => ?_, fun φ ψ hψ => ?_⟩
  · simp only [leveledPartitionFunction,
      partitionFunction_disjointUnion hQ hb hX hY α β φ ψ χ hχ]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp only [leveledPartitionFunction]
    exact (partitionFunction_gluing hQ hb (hX.disjointUnion hY) hZ h φ ψ hψ).const_mul _

/-! ## Gauge transformations -/

/-- Every leveled shaped triangulation is based gauge equivalent to itself. -/
theorem isBasedGaugeEquivalent_refl (α : X.Shape) (ℓ : ℝ) :
    α.IsBasedGaugeEquivalent α ℓ ℓ :=
  ⟨0, fun _ _ => rfl, fun t j => by simp [cyclicDiff, pairSum], by simp⟩

/-- The weights of the edges are gauge invariant. -/
theorem isBasedGaugeEquivalent_weight {α β : X.Shape} {ℓ ℓ' : ℝ}
    (h : α.IsBasedGaugeEquivalent β ℓ ℓ') (d : X.Edge) : β.weight d = α.weight d := by
  have := FurtherNotions.KnotTriangulations.isGaugeInvariant_weightForm d α β ℓ ℓ' h
  simpa only [FurtherNotions.KnotTriangulations.weightForm_angle] using this

/-- Based gauge equivalence is an equivalence relation on the leveled shapes. -/
theorem isBasedGaugeEquivalent_equivalence :
    Equivalence fun a b : X.Shape × ℝ => a.1.IsBasedGaugeEquivalent b.1 a.2 b.2 := by
  classical
  have hlevel : ∀ (g : X.Edge → ℝ) (α β : X.Shape) (ℓ ℓ' : ℝ),
      α.IsBasedGaugeEquivalent β ℓ ℓ' → ∑ x : X.Tet × TetEdge,
        g (X.edge x.1 x.2) * (1 / 3 - β.angle x.1 x.2.parameterIndex / Real.pi) =
      ∑ x : X.Tet × TetEdge,
        g (X.edge x.1 x.2) * (1 / 3 - α.angle x.1 x.2.parameterIndex / Real.pi) := by
    intro g α β ℓ ℓ' h
    have hw : ∀ γ : X.Shape, ∑ d, g d * γ.weight d =
        ∑ x : X.Tet × TetEdge, g (X.edge x.1 x.2) * γ.angle x.1 x.2.parameterIndex := by
      intro γ
      simp only [Shape.weight, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by simp
    have e := hw β
    simp only [isBasedGaugeEquivalent_weight h] at e
    simp only [mul_sub, Finset.sum_sub_distrib, mul_div_assoc', ← Finset.sum_div, ← e, hw α]
  refine ⟨fun a => isBasedGaugeEquivalent_refl a.1 a.2, fun {a b} h => ?_, fun {a b c} h h' => ?_⟩
  · obtain ⟨g, h4, h5, h6⟩ := id h
    refine ⟨-g, fun d hd => by simp [h4 d hd], fun t j => ?_, ?_⟩
    · have : ∀ k, X.pairSum (-g) t k = -X.pairSum g t k := fun k => by
        simp only [pairSum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ => by split <;> simp
      simp only [h5 t j, cyclicDiff, this]
      ring
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hlevel g _ _ _ _ h]
      linarith
  · obtain ⟨g, h4, h5, h6⟩ := id h
    obtain ⟨g', h4', h5', h6'⟩ := h'
    refine ⟨g + g', fun d hd => by simp [h4 d hd, h4' d hd], fun t j => ?_, ?_⟩
    · have : ∀ k, X.pairSum (g + g') t k = X.pairSum g t k + X.pairSum g' t k := fun k => by
        simp only [pairSum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by split <;> simp
      simp only [h5' t j, h5 t j, cyclicDiff, this]
      ring
    · rw [h6', hlevel g' _ _ _ _ h, h6]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring

/-- Gauge equivalence commutes with the change of orientation, the levels changing sign. -/
theorem isBasedGaugeEquivalent_reverse {α β : X.Shape} {ℓ ℓ' : ℝ}
    (h : α.IsBasedGaugeEquivalent β ℓ ℓ') :
    α.reverse.IsBasedGaugeEquivalent β.reverse (-ℓ) (-ℓ') := by
  obtain ⟨g, h4, h5, h6⟩ := h
  refine ⟨fun d => -g d, fun d hd => neg_eq_zero.2 (h4 d hd), fun t j => (h5 t j).trans ?_, ?_⟩
  · show _ = α.angle t j + _
    simp only [cyclicDiff, pairSum, reverse, Units.val_neg, Int.cast_neg]
    congr 2
    rw [neg_mul, ← mul_neg, neg_sub]
    congr 1
    have : ∀ k, (∑ s : TetEdge, if s.parameterIndex = k then -g (X.edge t s) else 0) =
        -∑ s : TetEdge, if s.parameterIndex = k then g (X.edge t s) else 0 := fun k => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by split <;> simp
    exact (congrArg₂ (fun a b : ℝ => a - b) (this (j - 1)) (this (j + 1))).trans (neg_sub_neg _ _)
      |>.symm
  · rw [h6, neg_add, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => (neg_mul _ _).symm)

/-- A tetrahedron alone has no gauge freedom: its angles and its level are fixed. -/
theorem tetrahedron_gauge {ε : ℤˣ} (α β : (tetrahedron ε).Shape) (ℓ ℓ' : ℝ)
    (h : α.IsBasedGaugeEquivalent β ℓ ℓ') : β.angle = α.angle ∧ ℓ' = ℓ := by
  obtain ⟨g, h4, h5, h6⟩ := h
  have hg : ∀ d, g d = 0 := fun d => h4 d ((tetrahedron_values ε α).2.2.2.1 d)
  refine ⟨funext fun t => funext fun j => ?_, by simpa [hg] using h6⟩
  simpa [cyclicDiff, pairSum, hg] using h5 t j

/-- For one positive tetrahedron with its first two sides glued, a gauge transformation moves
the angle at `02` down and the one at `03` up by the same amount `π g`, keeps the angle at the
interior edge `23` and raises the level by `g (1/3 - a/π)`. -/
theorem oneGluing_gauge (α β : oneGluing.Shape) (ℓ ℓ' : ℝ) :
    α.IsBasedGaugeEquivalent β ℓ ℓ' ↔
      ∃ g : ℝ, β.angle 0 0 = α.angle 0 0 ∧ β.angle 0 1 = α.angle 0 1 - Real.pi * g ∧
        β.angle 0 2 = α.angle 0 2 + Real.pi * g ∧
        ℓ' = ℓ + g * (1 / 3 - α.angle 0 0 / Real.pi) := by
  classical
  have hint := (oneGluing_values α).2.2.2.1
  constructor
  · rintro ⟨g, h4, h5, h6⟩
    have hg : ∀ s, s ≠ e23 → g (oneGluing.edge 0 s) = 0 := fun s hs => h4 _ (mt (hint s).1 hs)
    have k : ∀ j, β.angle 0 j =
        α.angle 0 j + Real.pi * oneGluing.cyclicDiff 0 (oneGluing.pairSum g 0) j := h5 0
    refine ⟨g (oneGluing.edge 0 e23), ?_, ?_, ?_, ?_⟩
    all_goals
      simp +decide [h6, k, cyclicDiff, pairSum, sum_six, hg, Fintype.sum_prod_type, index01,
        index02, index03, index12, index13, index23]
    all_goals ring
  · rintro ⟨g, h0, h1, h2, h6⟩
    refine ⟨fun d => if d = oneGluing.edge 0 e23 then g else 0, fun d hd => if_neg ?_,
      fun t j => ?_, ?_⟩
    · rintro rfl
      exact hd ((hint e23).2 rfl)
    · obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
      fin_cases j <;>
        simp +decide [h0, h1, h2, cyclicDiff, pairSum, sum_six, oneGluing_edge_eq_iff,
          oneGluingClass]
      ring
    · simp +decide [h6, sum_six, Fintype.sum_prod_type, oneGluing_edge_eq_iff, oneGluingClass,
        index23]

/-- At the shape with all angles `π/3` a gauge transformation does not change the level. -/
theorem gauge_level_regular (α β : X.Shape) (ℓ ℓ' : ℝ) (h : α.IsBasedGaugeEquivalent β ℓ ℓ')
    (hα : ∀ t j, α.angle t j = Real.pi / 3) : ℓ' = ℓ := by
  obtain ⟨g, -, -, h6⟩ := h
  have hp : Real.pi / 3 / Real.pi = 1 / 3 := by field_simp
  simpa [hα, hp] using h6

/-- The bijection induced by an isomorphism keeps the vertex opposite to a boundary face and the
sign of its tetrahedron. -/
theorem isIsomorphism_boundary {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (h : α.IsIsomorphism β e B)
    (s : X.BoundaryFace) : (B s).1.2 = s.1.2 ∧ Y.sign (B s).1.1 = X.sign s.1.1 := by
  rw [h.2.2 s]
  exact ⟨rfl, (h.1 _).1⟩

/-- If every side is glued to a side with the same opposite vertex, it is so in an isomorphic
triangulation: the figure-eight knot complement is no double of a tetrahedron. -/
theorem isIsomorphism_partner {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (h : α.IsIsomorphism β e B)
    (hX : ∀ s, (X.partner s).2 = s.2) (s : Y.Tet × Fin 4) : (Y.partner s).2 = s.2 := by
  have h := congrArg Prod.snd (h.2.1 (e.symm s.1, s.2))
  simpa [hX] using h

/-! ## The bipyramid of the pentagon identity -/

/-- Three tetrahedra around the edge `13` of five points `0, …, 4`, omitting `0`, `2`, `4`. -/
@[reducible] def threeBipyramid : OrderedTriangulation where
  Tet := Fin 3
  sign := ![1, 1, 1]
  partner := fun (t, i) =>
    (![![(0, 0), (1, 0), (0, 2), (2, 0)], ![(0, 1), (1, 1), (1, 2), (2, 2)],
      ![(0, 3), (2, 1), (1, 3), (2, 3)]] : Fin 3 → Fin 4 → Fin 3 × Fin 4) t i
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- Two tetrahedra of five points `0, …, 4`, omitting `1` and `3`, glued along the face `024`. -/
@[reducible] def twoBipyramid : OrderedTriangulation where
  Tet := Fin 2
  sign := ![1, 1]
  partner := fun (t, i) =>
    (![![(0, 0), (0, 1), (1, 1), (0, 3)], ![(1, 0), (0, 2), (1, 2), (1, 3)]] :
      Fin 2 → Fin 4 → Fin 2 × Fin 4) t i
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- Shapes of three tetrahedra in units of `π/12`. -/
def threeUnits : Fin 3 → Fin 3 → ℤ :=
  ![![1, 8, 3], ![2, 2, 8], ![1, 8, 3]]

/-- Shapes of two tetrahedra in units of `π/12`. -/
def twoUnits : Fin 2 → Fin 3 → ℤ :=
  ![![3, 5, 4], ![3, 5, 4]]

/-- A shape of the three tetrahedra with the edge `13` balanced. -/
def threeShape : threeBipyramid.Shape where
  angle t j := Real.pi / 12 * threeUnits t j
  angle_pos t j := mul_pos (by positivity) (by
    exact_mod_cast (by decide : ∀ t j, 0 < threeUnits t j) t j)
  sum_angle t := by
    rw [← Finset.mul_sum, ← Int.cast_sum, (by decide : ∀ t, ∑ j, threeUnits t j = 12) t]
    push_cast; ring

/-- The shape with the same sums at the nine edges of the bipyramid. -/
def twoShape : twoBipyramid.Shape where
  angle t j := Real.pi / 12 * twoUnits t j
  angle_pos t j := mul_pos (by positivity) (by
    exact_mod_cast (by decide : ∀ t j, 0 < twoUnits t j) t j)
  sum_angle t := by
    rw [← Finset.mul_sum, ← Int.cast_sum, (by decide : ∀ t, ∑ j, twoUnits t j = 12) t]
    push_cast; ring

/-- `fiveAngle` on integers. -/
def fiveCount (a i j : Fin 5) (v : Fin 3 → ℤ) : ℤ :=
  ∑ s : TetEdge, if s.1.image a.succAbove = {i, j} then v s.parameterIndex else 0

theorem fiveAngle_cast (a i j : Fin 5) (c : ℝ) (v : Fin 3 → ℤ) :
    fiveAngle a i j (fun k => c * v k) = c * fiveCount a i j v := by
  rw [fiveAngle, fiveCount, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by split <;> simp

/-- The difference of the following and the preceding entry. -/
def nextLessPrev (v : Fin 3 → ℤ) (j : Fin 3) : ℤ :=
  v (j + 1) - v (j - 1)

theorem cyclicDiff_threeShape (t : Fin 3) :
    threeBipyramid.cyclicDiff t (threeShape.angle t) =
      fun k => Real.pi / 12 * nextLessPrev (threeUnits t) k := by
  funext k
  have h : (![1, 1, 1] : Fin 3 → ℤˣ) t = 1 := by revert t; decide
  simp [cyclicDiff, threeShape, nextLessPrev, h]
  ring

/-- The boundary faces of the two bipyramids, matched by their vertices. -/
def bipyramidFaces : threeBipyramid.BoundaryFace ≃ twoBipyramid.BoundaryFace where
  toFun s := ⟨(![![(0, 0), (0, 0), (1, 0), (0, 0)], ![(0, 0), (0, 1), (1, 2), (0, 0)],
      ![(0, 0), (0, 3), (0, 0), (1, 3)]] : Fin 3 → Fin 4 → Fin 2 × Fin 4) s.1.1 s.1.2,
    by revert s; decide⟩
  invFun s := ⟨(![![(0, 0), (1, 1), (0, 0), (2, 1)], ![(0, 2), (0, 0), (1, 2), (2, 3)]] :
      Fin 2 → Fin 4 → Fin 3 × Fin 4) s.1.1 s.1.2,
    by revert s; decide⟩
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- The three tetrahedra, indexed by the points that they omit. -/
def threeIndex : {a : Fin 5 // a ≠ 1 ∧ a ≠ 3} ≃ Fin 3 where
  toFun a := (![0, 0, 1, 1, 2] : Fin 5 → Fin 3) a.1
  invFun t := ⟨(![0, 2, 4] : Fin 3 → Fin 5) t, by revert t; decide⟩
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- The two tetrahedra, indexed by the points that they omit. -/
def twoIndex : {a : Fin 5 // a = 1 ∨ a = 3} ≃ Fin 2 where
  toFun a := (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) a.1
  invFun t := ⟨(![1, 3] : Fin 2 → Fin 5) t, by revert t; decide⟩
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

set_option synthInstance.maxSize 1024 in
/-- The bipyramid of the pentagon identity: a leveled 3-2 move that lowers the level by `1/18`,
which is `P/3` for the constant `P` of that identity. -/
theorem bipyramid_isThreeTwoMove (ℓ : ℝ) :
    threeShape.IsThreeTwoMove twoShape ℓ (ℓ - 1 / 18) bipyramidFaces := by
  refine ⟨Empty, 1, 3, -1, (Equiv.sumEmpty _ _).trans threeIndex,
    (Equiv.sumEmpty _ _).trans twoIndex, by decide, by decide, by decide, fun o => o.elim,
    by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s s' (⟨r, a, k, l, h1, h2, rfl, rfl⟩ | ⟨o, -⟩)
    swap; · exact o.elim
    simp only [IsEmpty.exists_iff, or_false]
    revert h1 h2; revert r a k l
    decide
  · intro s
    simp only [IsEmpty.exists_iff, or_false]
    revert s
    decide
  · simp only [threeShape, fiveAngle_cast]
    rw [← Finset.mul_sum, ← Int.cast_sum,
      show (∑ r : {a : Fin 5 // a ≠ 1 ∧ a ≠ 3}, fiveCount r.1 1 3
        (threeUnits (((Equiv.sumEmpty _ Empty).trans threeIndex) (.inl r)))) = 24 by decide]
    push_cast; ring
  · intro i j hij hpq
    simp only [threeShape, twoShape, fiveAngle_cast]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum]
    congr 2
    revert i j
    decide
  · simp only [cyclicDiff_threeShape, fiveAngle_cast]
    rw [← Finset.mul_sum, ← Int.cast_sum,
      show (∑ r : {a : Fin 5 // a ≠ 1 ∧ a ≠ 3}, fiveCount r.1 1 3
        (nextLessPrev (threeUnits (((Equiv.sumEmpty _ Empty).trans threeIndex) (.inl r))))) = 4
        by decide]
    field_simp
    ring

/-- Whatever the indexing by five points, a leveled 3-2 move on this bipyramid lowers the level
by `1/18`. -/
theorem bipyramid_level (ℓ ℓ' : ℝ) (B : threeBipyramid.BoundaryFace ≃ twoBipyramid.BoundaryFace)
    (h : threeShape.IsThreeTwoMove twoShape ℓ ℓ' B) : ℓ' = ℓ - 1 / 18 := by
  obtain ⟨Rest, p, q, σ, u, v, hpq, hs, -, -, hg, -, -, -, -, -, hl⟩ := h
  have key : ∀ p q : Fin 5, p < q → ∀ f : {a : Fin 5 // a ≠ p ∧ a ≠ q} → Fin 3,
      (∀ (r r' : {a : Fin 5 // a ≠ p ∧ a ≠ q}) (k l : Fin 4),
        r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
          threeBipyramid.partner (f r, k) = (f r', l)) →
      ∑ r, fiveCount r.1 p q (nextLessPrev (threeUnits (f r))) = 4 := by
    decide +kernel
  rw [hl]
  have e := key p q hpq (fun r => u (.inl r)) hg
  simp only [cyclicDiff_threeShape, fiveAngle_cast]
  rw [← Finset.mul_sum, ← Int.cast_sum, e]
  field_simp
  ring

set_option synthInstance.maxSize 1024 in
/-- The charged pentagon identity, for every shape of its bipyramid: with `a = α₀/2π`, `c = α₂/2π`
of a tetrahedron, the first and the last pair of opposite edges, and `P = 2 (c₀ + a₂ + c₄) - 1/2`,
a leveled 3-2 move lowers the level by `P/3`, as the phase `exp (π i λ² P/3)` of that identity
requires of `exp (π i ℓ/4ℏ)`, where `λ² = -1/4ℏ`. -/
theorem bipyramid_pentagon_phase (α : threeBipyramid.Shape) {β : twoBipyramid.Shape} {ℓ ℓ' : ℝ}
    {B : threeBipyramid.BoundaryFace ≃ twoBipyramid.BoundaryFace}
    (h : α.IsThreeTwoMove β ℓ ℓ' B) :
    ℓ' = ℓ - 1 / 3 * ((α.angle 0 2 + α.angle 1 0 + α.angle 2 2) / Real.pi - 1 / 2) := by
  obtain ⟨Rest, p, q, σ, u, v, hpq, -, -, -, hg, -, -, -, hw, -, hl⟩ := h
  have key : ∀ p q : Fin 5, p < q → ∀ f : {a : Fin 5 // a ≠ p ∧ a ≠ q} → Fin 3,
      (∀ (r r' : {a : Fin 5 // a ≠ p ∧ a ≠ q}) (k l : Fin 4),
        r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
          threeBipyramid.partner (f r, k) = (f r', l)) →
      Function.Bijective f ∧ ∀ r, ∃ s₀ : TetEdge,
        s₀.parameterIndex = (![1, 2, 1] : Fin 3 → Fin 3) (f r) ∧
          ∀ s : TetEdge, s.1.image r.1.succAbove = {p, q} ↔ s = s₀ := by
    decide +kernel
  obtain ⟨hf, hedge⟩ := key p q hpq (fun r => u (.inl r)) hg
  have hsum : ∀ w : Fin 3 → Fin 3 → ℝ,
      ∑ r, fiveAngle r.1 p q (w (u (.inl r))) = w 0 1 + w 1 2 + w 2 1 := fun w => by
    rw [Finset.sum_congr rfl (g := fun r => w (u (.inl r))
        ((![1, 2, 1] : Fin 3 → Fin 3) (u (.inl r)))) fun r _ => ?_,
      hf.sum_comp (fun t => w t ((![1, 2, 1] : Fin 3 → Fin 3) t)), Fin.sum_univ_three]
    · rfl
    · obtain ⟨s₀, hs₀, hs⟩ := hedge r
      simp only [fiveAngle, hs, Finset.sum_ite_eq', Finset.mem_univ, if_true, hs₀]
  rw [hsum] at hw
  rw [hl, hsum fun t => threeBipyramid.cyclicDiff t (α.angle t)]
  have e := fun t => (Fin.sum_univ_three _).symm.trans (α.sum_angle t)
  have e₀ := e (0 : Fin 3)
  have e₁ := e (1 : Fin 3)
  have e₂ := e (2 : Fin 3)
  have hc : ∀ (t : Fin 3) (j : Fin 3), threeBipyramid.cyclicDiff t (α.angle t) j =
      α.angle t (j + 1) - α.angle t (j - 1) := fun t j => by
    have h1 : (![1, 1, 1] : Fin 3 → ℤˣ) t = 1 := by revert t; decide
    simp [cyclicDiff, h1]
  simp only [hc, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) - 1 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) - 1 = 1 from rfl]
  field_simp
  linarith

set_option synthInstance.maxSize 1024 in
/-- The explicit map of p.7: every shape of the three tetrahedra with angles of sum `2π` at the
edge `13` has one image under the move, whose angles are sums of two angles. -/
theorem bipyramid_isThreeTwoMove_iff (α : threeBipyramid.Shape) (β : twoBipyramid.Shape)
    (ℓ ℓ' : ℝ) : α.IsThreeTwoMove β ℓ ℓ' bipyramidFaces ↔
      α.angle 0 1 + α.angle 1 2 + α.angle 2 1 = 2 * Real.pi ∧
      β.angle 0 = ![α.angle 0 0 + α.angle 1 0, α.angle 1 1 + α.angle 2 2,
        α.angle 0 2 + α.angle 2 0] ∧
      β.angle 1 = ![α.angle 1 0 + α.angle 2 0, α.angle 0 2 + α.angle 1 1,
        α.angle 0 0 + α.angle 2 2] ∧
      ℓ' = ℓ - 1 / 3 * ((α.angle 0 2 + α.angle 1 0 + α.angle 2 2) / Real.pi - 1 / 2) := by
  have h3 : ∀ F : {a : Fin 5 // a ≠ 1 ∧ a ≠ 3} → ℝ,
      ∑ r, F r = F ⟨0, by decide⟩ + F ⟨2, by decide⟩ + F ⟨4, by decide⟩ := fun F => by
    rw [show (Finset.univ : Finset {a : Fin 5 // a ≠ 1 ∧ a ≠ 3}) =
      {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  have h2 : ∀ F : {a : Fin 5 // a = 1 ∨ a = 3} → ℝ,
      ∑ r, F r = F ⟨1, by decide⟩ + F ⟨3, by decide⟩ := fun F => by
    rw [show (Finset.univ : Finset {a : Fin 5 // a = 1 ∨ a = 3}) =
      {⟨1, by decide⟩, ⟨3, by decide⟩} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton]
  constructor
  · intro h
    have hl := bipyramid_pentagon_phase α h
    obtain ⟨Rest, p, q, σ, u, v, hpq, -, -, -, hg, hg', -, -, hw, h9, -⟩ := h
    have key : ∀ p q : Fin 5, p < q → ∀ f : {a : Fin 5 // a ≠ p ∧ a ≠ q} → Fin 3,
        (∀ (r r' : {a : Fin 5 // a ≠ p ∧ a ≠ q}) (k l : Fin 4),
          r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
            threeBipyramid.partner (f r, k) = (f r', l)) →
        p = 1 ∧ q = 3 ∧ ∀ r, f r = (![0, 0, 1, 1, 2] : Fin 5 → Fin 3) r.1 := by
      decide +kernel
    have key' : ∀ g : {a : Fin 5 // a = 1 ∨ a = 3} → Fin 2,
        (∀ (r r' : {a : Fin 5 // a = 1 ∨ a = 3}) (k l : Fin 4),
          r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
            twoBipyramid.partner (g r, k) = (g r', l)) →
        ∀ r, g r = (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) r.1 := by
      decide +kernel
    obtain ⟨rfl, rfl, hf⟩ := key p q hpq (fun r => u (.inl r)) hg
    have hf' := key' (fun r => v (.inl r)) hg'
    simp only [h3, h2, hf, hf'] at hw h9
    have e30 := h9 3 0 (by decide) (by decide)
    have e32 := h9 3 2 (by decide) (by decide)
    have e34 := h9 3 4 (by decide) (by decide)
    have e10 := h9 1 0 (by decide) (by decide)
    have e12 := h9 1 2 (by decide) (by decide)
    have e14 := h9 1 4 (by decide) (by decide)
    simp +decide [fiveAngle, sum_six, index01, index02, index03, index12, index13, index23]
      at hw e30 e32 e34 e10 e12 e14
    refine ⟨hw, ?_, ?_, hl⟩
    · funext j
      fin_cases j <;> simp <;> linarith
    · funext j
      fin_cases j <;> simp <;> linarith
  · rintro ⟨hw, h0, h1, rfl⟩
    have e := fun t => (Fin.sum_univ_three _).symm.trans (α.sum_angle t)
    have e₀ := e (0 : Fin 3)
    have e₁ := e (1 : Fin 3)
    have e₂ := e (2 : Fin 3)
    refine ⟨Empty, 1, 3, -1, (Equiv.sumEmpty _ _).trans threeIndex,
      (Equiv.sumEmpty _ _).trans twoIndex, by decide, by decide, by decide, fun o => o.elim,
      by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · rintro s s' (⟨r, a, k, l, h1, h2, rfl, rfl⟩ | ⟨o, -⟩)
      swap; · exact o.elim
      simp only [IsEmpty.exists_iff, or_false]
      revert h1 h2; revert r a k l
      decide
    · intro s
      simp only [IsEmpty.exists_iff, or_false]
      revert s
      decide
    · rw [h3]
      simpa +decide [fiveAngle, sum_six, threeIndex, index02, index12, index13] using hw
    · intro i j hij hpq
      rw [h3, h2]
      revert hij hpq
      fin_cases i <;> fin_cases j <;>
        simp +decide [fiveAngle, sum_six, threeIndex, twoIndex, index01, index02, index03, index12,
          index13, index23, h0, h1] <;> linarith
    · rw [h3]
      simp +decide [fiveAngle, sum_six, threeIndex, index02, index12, index13, cyclicDiff]
      field_simp
      linarith

/-- `threeUnits` moved by a gauge transformation at the edge `13`. -/
def shiftedUnits : Fin 3 → Fin 3 → ℤ :=
  ![![2, 8, 2], ![1, 3, 8], ![2, 8, 2]]

/-- A shape gauge equivalent to `threeShape`. -/
def shiftedShape : threeBipyramid.Shape where
  angle t j := Real.pi / 12 * shiftedUnits t j
  angle_pos t j := mul_pos (by positivity) (by
    exact_mod_cast (by decide : ∀ t j, 0 < shiftedUnits t j) t j)
  sum_angle t := by
    rw [← Finset.mul_sum, ← Int.cast_sum, (by decide : ∀ t, ∑ j, shiftedUnits t j = 12) t]
    push_cast; ring

theorem cyclicDiff_shiftedShape (t : Fin 3) :
    threeBipyramid.cyclicDiff t (shiftedShape.angle t) =
      fun k => Real.pi / 12 * nextLessPrev (shiftedUnits t) k := by
  funext k
  have h : (![1, 1, 1] : Fin 3 → ℤˣ) t = 1 := by revert t; decide
  simp [cyclicDiff, shiftedShape, nextLessPrev, h]
  ring

/-- The edge `13` in each of the three tetrahedra. -/
def isPivot (x : Fin 3 × TetEdge) : Bool :=
  decide (x.2.1 = (![{0, 2}, {1, 2}, {1, 3}] : Fin 3 → Finset (Fin 4)) x.1)

set_option synthInstance.maxSize 1024 in
theorem isPivot_edgeStep {x y : Fin 3 × TetEdge} (h : threeBipyramid.EdgeStep x y) :
    isPivot x = isPivot y := by
  obtain ⟨i, j, k, h1, h2, h3, h4⟩ := h
  revert h1 h2 h3 h4
  revert x y i j k
  decide +kernel

/-- The function `1/12` on the edge `13` and zero on the other edges. -/
def pivotValue : threeBipyramid.Edge → ℝ :=
  Quot.lift (fun x => if isPivot x then 1 / 12 else 0) fun _ _ h => by rw [isPivot_edgeStep h]

set_option synthInstance.maxSize 1024 in
/-- Gauge transformations at `13` commute with the move, as the theorem of p.8 asks: the shifted
shape with the shifted level goes to the same two tetrahedra with the same level.  With the term
of the level added, the two levels would differ by `1/6`; so would they for the other cyclic
order of the pairs of edges. -/
theorem bipyramid_gauge_move (ℓ : ℝ) :
    threeShape.IsBasedGaugeEquivalent shiftedShape ℓ (ℓ - 1 / 12) ∧
      threeShape.IsThreeTwoMove twoShape ℓ (ℓ - 1 / 18) bipyramidFaces ∧
      shiftedShape.IsThreeTwoMove twoShape (ℓ - 1 / 12) (ℓ - 1 / 18) bipyramidFaces := by
  refine ⟨⟨pivotValue, ?_, ?_, ?_⟩, bipyramid_isThreeTwoMove ℓ, ?_⟩
  · intro d hd
    by_contra hne
    induction d using Quot.ind with
    | _ x =>
      refine hd fun t i s hb hi he => hne ?_
      have hv := congrArg pivotValue he
      simp only [edge, pivotValue] at hv ⊢
      have hn : ∀ t i s, threeBipyramid.partner (t, i) = (t, i) → i ∉ (s : TetEdge).1 →
          isPivot (t, s) = false := by decide +kernel
      rw [hn t i s hb hi] at hv
      simpa using hv.symm
  · intro t j
    fin_cases t <;> fin_cases j <;>
      simp +decide [threeShape, shiftedShape, threeUnits, shiftedUnits, cyclicDiff, pairSum,
        sum_six, edge, pivotValue, isPivot] <;>
      ring
  · simp +decide [Fintype.sum_prod_type, Fin.sum_univ_three, sum_six, edge, pivotValue, isPivot,
      threeShape, threeUnits, index02, index12, index13]
    field_simp
    ring
  · refine ⟨Empty, 1, 3, -1, (Equiv.sumEmpty _ _).trans threeIndex,
      (Equiv.sumEmpty _ _).trans twoIndex, by decide, by decide, by decide, fun o => o.elim,
      by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · rintro s s' (⟨r, a, k, l, h1, h2, rfl, rfl⟩ | ⟨o, -⟩)
      swap; · exact o.elim
      simp only [IsEmpty.exists_iff, or_false]
      revert h1 h2; revert r a k l
      decide
    · intro s
      simp only [IsEmpty.exists_iff, or_false]
      revert s
      decide
    · simp only [shiftedShape, fiveAngle_cast]
      rw [← Finset.mul_sum, ← Int.cast_sum,
        show (∑ r : {a : Fin 5 // a ≠ 1 ∧ a ≠ 3}, fiveCount r.1 1 3
          (shiftedUnits (((Equiv.sumEmpty _ Empty).trans threeIndex) (.inl r)))) = 24 by decide]
      push_cast; ring
    · intro i j hij hpq
      simp only [shiftedShape, twoShape, fiveAngle_cast]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum]
      congr 2
      revert i j
      decide
    · simp only [cyclicDiff_shiftedShape, fiveAngle_cast]
      rw [← Finset.mul_sum, ← Int.cast_sum,
        show (∑ r : {a : Fin 5 // a ≠ 1 ∧ a ≠ 3}, fiveCount r.1 1 3
          (nextLessPrev (shiftedUnits (((Equiv.sumEmpty _ Empty).trans threeIndex) (.inl r))))) =
          -2 by decide]
      field_simp
      ring

/-- With the term of the level added, as printed, gauge equivalent leveled shapes would go by
the move to two levels: `ℓ + 1/18` from `threeShape`, `ℓ - 1/12 - 1/36` from `shiftedShape`. -/
theorem bipyramid_printed_sign (ℓ : ℝ) :
    let c : threeBipyramid.Shape → ℝ := fun a => (6 * Real.pi)⁻¹ *
      ∑ r : {a : Fin 5 // a ≠ 1 ∧ a ≠ 3},
        fiveAngle r.1 1 3 (threeBipyramid.cyclicDiff (threeIndex r) (a.angle (threeIndex r)))
    ℓ + c threeShape ≠ ℓ - 1 / 12 + c shiftedShape := by
  intro c
  have h₁ : c threeShape = 1 / 18 := by
    simp only [c, cyclicDiff_threeShape, fiveAngle_cast]
    rw [← Finset.mul_sum, ← Int.cast_sum,
      show (∑ r : {a : Fin 5 // a ≠ 1 ∧ a ≠ 3}, fiveCount r.1 1 3
        (nextLessPrev (threeUnits (threeIndex r)))) = 4 by decide]
    field_simp
    ring
  have h₂ : c shiftedShape = -1 / 36 := by
    simp only [c, cyclicDiff_shiftedShape, fiveAngle_cast]
    rw [← Finset.mul_sum, ← Int.cast_sum,
      show (∑ r : {a : Fin 5 // a ≠ 1 ∧ a ≠ 3}, fiveCount r.1 1 3
        (nextLessPrev (shiftedUnits (threeIndex r)))) = -2 by decide]
    field_simp
    ring
  rw [h₁, h₂]
  linarith

/-- Units of the shape of two regular tetrahedra. -/
def regularUnits : Fin 2 → Fin 3 → ℤ :=
  fun _ _ => 4

/-- The two tetrahedra without `13`, regular. -/
def regular13 : twoBipyramid.Shape where
  angle _ _ := Real.pi / 3
  angle_pos _ _ := div_pos Real.pi_pos (by norm_num)
  sum_angle _ := by simp; ring

set_option synthInstance.maxSize 1024 in
/-- The sums at the nine edges determine the shape: the two regular tetrahedra are not obtained
from this shape of the three. -/
theorem bipyramid_not_regular (ℓ ℓ' : ℝ)
    (B : threeBipyramid.BoundaryFace ≃ twoBipyramid.BoundaryFace) :
    ¬ threeShape.IsThreeTwoMove regular13 ℓ ℓ' B := by
  rintro ⟨Rest, p, q, σ, u, v, hpq, -, -, -, hg, hg', -, -, -, h9, -⟩
  have key : ∀ p q : Fin 5, p < q → ∀ f : {a : Fin 5 // a ≠ p ∧ a ≠ q} → Fin 3,
      (∀ (r r' : {a : Fin 5 // a ≠ p ∧ a ≠ q}) (k l : Fin 4),
        r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
          threeBipyramid.partner (f r, k) = (f r', l)) →
      ∀ g : {a : Fin 5 // a = p ∨ a = q} → Fin 2,
      (∀ (r r' : {a : Fin 5 // a = p ∨ a = q}) (k l : Fin 4),
        r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
          twoBipyramid.partner (g r, k) = (g r', l)) →
      ∃ i j : Fin 5, i ≠ j ∧ ({i, j} : Finset (Fin 5)) ≠ {p, q} ∧
        ∑ r, fiveCount r.1 i j (threeUnits (f r)) ≠
          ∑ a, fiveCount a.1 i j (regularUnits (g a)) := by
    decide +kernel
  obtain ⟨i, j, hij, hpq', hne⟩ :=
    key p q hpq (fun r => u (.inl r)) hg (fun a => v (.inl a)) hg'
  have h := h9 i j hij hpq'
  have hreg : ∀ t, regular13.angle t =
      fun k => Real.pi / 12 * regularUnits t k := fun t => by
    funext k; simp [regular13, regularUnits]; ring
  simp only [threeShape, hreg, fiveAngle_cast] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum] at h
  exact hne (by exact_mod_cast mul_left_cancel₀ (by positivity) h)

/-- Three tetrahedra around the edge `01` of five points, omitting `2`, `3`, `4`. -/
@[reducible] def threeBipyramid01 : OrderedTriangulation where
  Tet := Fin 3
  sign := ![1, -1, 1]
  partner := fun (t, i) =>
    (![![(0, 0), (0, 1), (1, 2), (2, 2)], ![(1, 0), (1, 1), (0, 2), (2, 3)],
      ![(2, 0), (2, 1), (0, 3), (1, 3)]] : Fin 3 → Fin 4 → Fin 3 × Fin 4) t i
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- Two tetrahedra of five points omitting `0` and `1`, glued along the face `234`. -/
@[reducible] def twoBipyramid01 : OrderedTriangulation where
  Tet := Fin 2
  sign := ![-1, 1]
  partner := fun (t, i) =>
    (![![(1, 0), (0, 1), (0, 2), (0, 3)], ![(0, 0), (1, 1), (1, 2), (1, 3)]] :
      Fin 2 → Fin 4 → Fin 2 × Fin 4) t i
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- Units of three tetrahedra with the angle `2π/3` at the edge `01`. -/
def units01 : Fin 3 → Fin 3 → ℤ :=
  fun _ => ![8, 2, 2]

/-- The shape of the three tetrahedra around the edge `01`. -/
def shape01 : threeBipyramid01.Shape where
  angle t j := Real.pi / 12 * units01 t j
  angle_pos t j := mul_pos (by positivity) (by
    exact_mod_cast (by decide : ∀ t j, 0 < units01 t j) t j)
  sum_angle t := by
    rw [← Finset.mul_sum, ← Int.cast_sum, (by decide : ∀ t, ∑ j, units01 t j = 12) t]
    push_cast; ring

/-- The two tetrahedra without `01`, regular. -/
def regular01 : twoBipyramid01.Shape where
  angle _ _ := Real.pi / 3
  angle_pos _ _ := div_pos Real.pi_pos (by norm_num)
  sum_angle _ := by simp; ring

/-- The boundary faces of the bipyramids around `01`, matched by their vertices. -/
def faces01 : threeBipyramid01.BoundaryFace ≃ twoBipyramid01.BoundaryFace where
  toFun s := ⟨(![![(0, 1), (1, 1), (0, 0), (0, 0)], ![(0, 2), (1, 2), (0, 0), (0, 0)],
      ![(0, 3), (1, 3), (0, 0), (0, 0)]] : Fin 3 → Fin 4 → Fin 2 × Fin 4) s.1.1 s.1.2,
    by revert s; decide⟩
  invFun s := ⟨(![![(0, 0), (0, 0), (1, 0), (2, 0)], ![(0, 0), (0, 1), (1, 1), (2, 1)]] :
      Fin 2 → Fin 4 → Fin 3 × Fin 4) s.1.1 s.1.2,
    by revert s; decide⟩
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- The three tetrahedra around `01`, indexed by the points that they omit. -/
def index01' : {a : Fin 5 // a ≠ 0 ∧ a ≠ 1} ≃ Fin 3 where
  toFun a := (![0, 0, 0, 1, 2] : Fin 5 → Fin 3) a.1
  invFun t := ⟨(![2, 3, 4] : Fin 3 → Fin 5) t, by revert t; decide⟩
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- The two tetrahedra without `01`, indexed by the points that they omit. -/
def coindex01 : {a : Fin 5 // a = 0 ∨ a = 1} ≃ Fin 2 where
  toFun a := (![0, 1, 1, 1, 1] : Fin 5 → Fin 2) a.1
  invFun t := ⟨(![0, 1] : Fin 2 → Fin 5) t, by revert t; decide⟩
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

set_option synthInstance.maxSize 1024 in
/-- Around a general edge the signs alternate: the move around the edge `01` to two regular
tetrahedra keeps the level and has tetrahedra of both signs on both sides. -/
theorem bipyramid01_isThreeTwoMove (ℓ : ℝ) :
    shape01.IsThreeTwoMove regular01 ℓ ℓ faces01 := by
  have hreg : ∀ t, regular01.angle t =
      fun k => Real.pi / 12 * regularUnits t k := fun t => by
    funext k; simp [regular01, regularUnits]; ring
  refine ⟨Empty, 0, 1, -1, (Equiv.sumEmpty _ _).trans index01',
    (Equiv.sumEmpty _ _).trans coindex01, by decide, by decide, by decide, fun o => o.elim,
    by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s s' (⟨r, a, k, l, h1, h2, rfl, rfl⟩ | ⟨o, -⟩)
    swap; · exact o.elim
    simp only [IsEmpty.exists_iff, or_false]
    revert h1 h2; revert r a k l
    decide
  · intro s
    simp only [IsEmpty.exists_iff, or_false]
    revert s
    decide
  · simp only [shape01, fiveAngle_cast]
    rw [← Finset.mul_sum, ← Int.cast_sum,
      show (∑ r : {a : Fin 5 // a ≠ 0 ∧ a ≠ 1}, fiveCount r.1 0 1
        (units01 (((Equiv.sumEmpty _ Empty).trans index01') (.inl r)))) = 24 by decide]
    push_cast; ring
  · intro i j hij hpq
    simp only [shape01, hreg, fiveAngle_cast]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum]
    congr 2
    revert i j
    decide
  · have hd : ∀ t : Fin 3, threeBipyramid01.cyclicDiff t (shape01.angle t) =
        fun k => Real.pi / 12 * ((threeBipyramid01.sign t * nextLessPrev (units01 t) k : ℤ)) :=
      fun t => funext fun k => by simp [cyclicDiff, shape01, nextLessPrev]; ring
    simp only [hd, fiveAngle_cast]
    rw [← Finset.mul_sum, ← Int.cast_sum,
      show (∑ r : {a : Fin 5 // a ≠ 0 ∧ a ≠ 1}, fiveCount r.1 0 1 (fun k =>
        (threeBipyramid01.sign (((Equiv.sumEmpty _ Empty).trans index01') (.inl r)) : ℤ) *
        nextLessPrev (units01 (((Equiv.sumEmpty _ Empty).trans index01') (.inl r))) k)) = 0
        by decide]
    simp

/-- Units of three tetrahedra around `01`, the negative one with different angles at its other
edges. -/
def skewUnits01 : Fin 3 → Fin 3 → ℤ :=
  ![![8, 2, 2], ![8, 1, 3], ![8, 2, 2]]

/-- Units of the two tetrahedra with the same sums at the nine edges. -/
def skewCounits01 : Fin 2 → Fin 3 → ℤ :=
  ![![5, 4, 3], ![3, 4, 5]]

/-- The shape of the three tetrahedra. -/
def skewShape01 : threeBipyramid01.Shape where
  angle t j := Real.pi / 12 * skewUnits01 t j
  angle_pos t j := mul_pos (by positivity) (by
    exact_mod_cast (by decide : ∀ t j, 0 < skewUnits01 t j) t j)
  sum_angle t := by
    rw [← Finset.mul_sum, ← Int.cast_sum, (by decide : ∀ t, ∑ j, skewUnits01 t j = 12) t]
    push_cast; ring

/-- The shape of the two tetrahedra. -/
def skewCoshape01 : twoBipyramid01.Shape where
  angle t j := Real.pi / 12 * skewCounits01 t j
  angle_pos t j := mul_pos (by positivity) (by
    exact_mod_cast (by decide : ∀ t j, 0 < skewCounits01 t j) t j)
  sum_angle t := by
    rw [← Finset.mul_sum, ← Int.cast_sum, (by decide : ∀ t, ∑ j, skewCounits01 t j = 12) t]
    push_cast; ring

theorem cyclicDiff_skewShape01 (t : Fin 3) :
    threeBipyramid01.cyclicDiff t (skewShape01.angle t) = fun k =>
      Real.pi / 12 * (((threeBipyramid01.sign t : ℤ) * nextLessPrev (skewUnits01 t) k : ℤ)) :=
  funext fun k => by simp [cyclicDiff, skewShape01, nextLessPrev]; ring

set_option synthInstance.maxSize 1024 in
/-- A negative tetrahedron enters the level with the opposite cyclic order of its edges: the move
around `01` lowers the level by `1/36`, and not by `-1/36`. -/
theorem bipyramid01_level (ℓ ℓ' : ℝ) :
    skewShape01.IsThreeTwoMove skewCoshape01 ℓ ℓ' faces01 ↔ ℓ' = ℓ - 1 / 36 := by
  constructor
  · rintro ⟨Rest, p, q, σ, u, v, hpq, -, -, -, hg, -, -, -, -, -, hl⟩
    have key : ∀ p q : Fin 5, p < q → ∀ f : {a : Fin 5 // a ≠ p ∧ a ≠ q} → Fin 3,
        (∀ (r r' : {a : Fin 5 // a ≠ p ∧ a ≠ q}) (k l : Fin 4),
          r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
            threeBipyramid01.partner (f r, k) = (f r', l)) →
        ∑ r, fiveCount r.1 p q (fun k =>
          (threeBipyramid01.sign (f r) : ℤ) * nextLessPrev (skewUnits01 (f r)) k) = 2 := by
      decide +kernel
    have e := key p q hpq (fun r => u (.inl r)) hg
    rw [hl]
    simp only [cyclicDiff_skewShape01, fiveAngle_cast]
    rw [← Finset.mul_sum, ← Int.cast_sum, e]
    push_cast
    field_simp
    ring
  · rintro rfl
    refine ⟨Empty, 0, 1, -1, (Equiv.sumEmpty _ _).trans index01',
      (Equiv.sumEmpty _ _).trans coindex01, by decide, by decide, by decide, fun o => o.elim,
      by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · rintro s s' (⟨r, a, k, l, h1, h2, rfl, rfl⟩ | ⟨o, -⟩)
      swap; · exact o.elim
      simp only [IsEmpty.exists_iff, or_false]
      revert h1 h2; revert r a k l
      decide
    · intro s
      simp only [IsEmpty.exists_iff, or_false]
      revert s
      decide
    · simp only [skewShape01, fiveAngle_cast]
      rw [← Finset.mul_sum, ← Int.cast_sum,
        show (∑ r : {a : Fin 5 // a ≠ 0 ∧ a ≠ 1}, fiveCount r.1 0 1
          (skewUnits01 (((Equiv.sumEmpty _ Empty).trans index01') (.inl r)))) = 24 by decide]
      push_cast; ring
    · intro i j hij hpq
      simp only [skewShape01, skewCoshape01, fiveAngle_cast]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum]
      congr 2
      revert i j
      decide
    · simp only [cyclicDiff_skewShape01, fiveAngle_cast]
      rw [← Finset.mul_sum, ← Int.cast_sum,
        show (∑ r : {a : Fin 5 // a ≠ 0 ∧ a ≠ 1}, fiveCount r.1 0 1 (fun k =>
          (threeBipyramid01.sign (((Equiv.sumEmpty _ Empty).trans index01') (.inl r)) : ℤ) *
          nextLessPrev (skewUnits01 (((Equiv.sumEmpty _ Empty).trans index01') (.inl r))) k)) = 2
          by decide]
      push_cast
      field_simp
      ring

/-- The cyclic order of a positive tetrahedron is `01, 02, 03`, and the opposite one that of a
negative tetrahedron. -/
theorem cyclicDiff_values :
    twoBipyramid01.cyclicDiff 1 ![0, 1, 0] 0 = 1 ∧
      twoBipyramid01.cyclicDiff 0 ![0, 1, 0] 0 = -1 := by
  simp [cyclicDiff]

set_option synthInstance.maxSize 1024 in
/-- A move on this bipyramid matches the boundary faces by their vertices. -/
theorem bipyramid_faces (ℓ ℓ' : ℝ) (B : threeBipyramid.BoundaryFace ≃ twoBipyramid.BoundaryFace)
    (h : threeShape.IsThreeTwoMove twoShape ℓ ℓ' B) : B = bipyramidFaces := by
  obtain ⟨Rest, p, q, σ, u, v, hpq, -, -, -, hg, hg', -, hB, -⟩ := h
  have key : ∀ p q : Fin 5, p < q → ∀ f : {a : Fin 5 // a ≠ p ∧ a ≠ q} → Fin 3,
      (∀ (r r' : {a : Fin 5 // a ≠ p ∧ a ≠ q}) (k l : Fin 4),
        r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
          threeBipyramid.partner (f r, k) = (f r', l)) →
      ∀ g : {a : Fin 5 // a = p ∨ a = q} → Fin 2,
      (∀ (r r' : {a : Fin 5 // a = p ∨ a = q}) (k l : Fin 4),
        r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
          twoBipyramid.partner (g r, k) = (g r', l)) →
      ∀ (s : threeBipyramid.BoundaryFace) (r : {a : Fin 5 // a ≠ p ∧ a ≠ q})
        (a : {a : Fin 5 // a = p ∨ a = q}) (k l : Fin 4),
        r.1.succAbove k = a.1 → a.1.succAbove l = r.1 → s.1 = (f r, k) →
          (bipyramidFaces s).1 = (g a, l) := by
    decide +kernel
  have hR : IsEmpty Rest := by
    have : Finite Rest := Finite.of_injective (fun o => u (.inr o)) fun a b h => by simpa using h
    have hc : ∀ p q : Fin 5, p < q →
        Fintype.card {a : Fin 5 // a ≠ p ∧ a ≠ q} = 3 := by decide
    have h3 := Nat.card_congr u
    rw [Nat.card_sum, Nat.card_eq_fintype_card, hc p q hpq, Nat.card_fin] at h3
    exact Finite.card_eq_zero_iff.1 (by omega)
  refine Equiv.ext fun s => Subtype.ext ?_
  rcases hB s with ⟨r, a, k, l, h1, h2, hs, hs'⟩ | ⟨o, -⟩
  · rw [hs']
    exact (key p q hpq (fun r => u (.inl r)) hg (fun a => v (.inl a)) hg' s r a k l h1 h2 hs).symm
  · exact hR.elim o

/-- A positive tetrahedron outside the bipyramid. -/
@[reducible] def spareTetrahedron : OrderedTriangulation where
  Tet := Fin 1
  sign _ := 1
  partner := id
  partner_involutive _ := rfl
  sign_partner _ h := absurd rfl h

/-- A tetrahedron outside the bipyramid keeps its angles in a move. -/
theorem bipyramid_outside (α β : spareTetrahedron.Shape) (ℓ ℓ' : ℝ)
    (B : (threeBipyramid.disjointUnion spareTetrahedron).BoundaryFace ≃
      (twoBipyramid.disjointUnion spareTetrahedron).BoundaryFace)
    (h : (threeShape.disjointUnion α).IsThreeTwoMove (twoShape.disjointUnion β) ℓ ℓ' B) :
    β.angle = α.angle := by
  obtain ⟨Rest, p, q, σ, u, v, hpq, -, -, hr, hg, hg', -⟩ := h
  have inner : ∀ p q : Fin 5, p < q →
      (∀ r : {a : Fin 5 // a ≠ p ∧ a ≠ q}, ∃ r' : {a : Fin 5 // a ≠ p ∧ a ≠ q}, r' ≠ r ∧
        ∃ k l : Fin 4, r.1.succAbove k = r'.1 ∧ r'.1.succAbove l = r.1) ∧
      (∀ r : {a : Fin 5 // a = p ∨ a = q}, ∃ r' : {a : Fin 5 // a = p ∨ a = q}, r' ≠ r ∧
        ∃ k l : Fin 4, r.1.succAbove k = r'.1 ∧ r'.1.succAbove l = r.1) := by
    decide +kernel
  obtain ⟨o, ho⟩ : ∃ o, u (.inr o) = (.inr 0 : Fin 3 ⊕ Fin 1) := by
    rcases hx : u.symm (.inr 0 : Fin 3 ⊕ Fin 1) with r | o
    · obtain ⟨r', hne, k, l, h1, h2⟩ := (inner p q hpq).1 r
      have hu : u (.inl r) = (.inr 0 : Fin 3 ⊕ Fin 1) :=
        (congrArg u hx.symm).trans (u.apply_symm_apply _)
      have h := hg r r' k l h1 h2
      rw [hu] at h
      exact (hne (Sum.inl_injective (u.injective ((congrArg Prod.fst h).symm.trans hu.symm)))).elim
    · exact ⟨o, (congrArg u hx.symm).trans (u.apply_symm_apply _)⟩
  obtain ⟨o', ho'⟩ : ∃ o, v (.inr o) = (.inr 0 : Fin 2 ⊕ Fin 1) := by
    rcases hx : v.symm (.inr 0 : Fin 2 ⊕ Fin 1) with r | o
    · obtain ⟨r', hne, k, l, h1, h2⟩ := (inner p q hpq).2 r
      have hv : v (.inl r) = (.inr 0 : Fin 2 ⊕ Fin 1) :=
        (congrArg v hx.symm).trans (v.apply_symm_apply _)
      have h := hg' r r' k l h1 h2
      rw [hv] at h
      exact (hne (Sum.inl_injective (v.injective ((congrArg Prod.fst h).symm.trans hv.symm)))).elim
    · exact ⟨o, (congrArg v hx.symm).trans (v.apply_symm_apply _)⟩
  have : Finite Rest := Finite.of_injective (fun o => u (.inr o)) fun a b h => by simpa using h
  have hc : ∀ p q : Fin 5, p < q →
      Fintype.card {a : Fin 5 // a ≠ p ∧ a ≠ q} = 3 := by decide
  have h4 := Nat.card_congr u
  rw [Nat.card_sum, Nat.card_eq_fintype_card, hc p q hpq] at h4
  have h4' : 3 + Nat.card Rest = 4 := h4.trans (by
    show Nat.card (Fin 3 ⊕ Fin 1) = 4
    simp)
  obtain rfl : o' = o := (Finite.card_le_one_iff_subsingleton.1 (by omega)).elim _ _
  have h := (hr o').2
  rw [ho, ho'] at h
  funext t
  obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
  exact h

/-- The sums at the nine edges of the boundary force the angles at the inner edge to sum to `2π`. -/
theorem threeTwo_balanced (α : X.Shape) (β : Y.Shape) {p q : Fin 5} (hpq : p < q)
    (f : {a : Fin 5 // a ≠ p ∧ a ≠ q} → X.Tet) (g : {a : Fin 5 // a = p ∨ a = q} → Y.Tet)
    (h : ∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {p, q} →
      ∑ r, fiveAngle r.1 i j (α.angle (f r)) = ∑ a, fiveAngle a.1 i j (β.angle (g a))) :
    ∑ r, fiveAngle r.1 p q (α.angle (f r)) = 2 * Real.pi := by
  classical
  let P : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun x => x.1 < x.2
  have hcount : ∀ (a : Fin 5) (s : TetEdge),
      (P.filter fun x => s.1.image a.succAbove = {x.1, x.2}).card = 1 := by decide +kernel
  have hsum : ∀ (a : Fin 5) (w : Fin 3 → ℝ),
      ∑ x ∈ P, fiveAngle a x.1 x.2 w = 2 * ∑ j, w j := fun a w => by
    simp only [fiveAngle]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_filter, Finset.sum_const, hcount, one_smul, sum_six, index01,
      index02, index03, index12, index13, index23, Fin.sum_univ_three]
    ring
  have hzero : ∀ a : {a : Fin 5 // a = p ∨ a = q}, fiveAngle a.1 p q (β.angle (g a)) = 0 := by
    have hn : ∀ p q : Fin 5, p < q → ∀ (a : {a : Fin 5 // a = p ∨ a = q}) (s : TetEdge),
        s.1.image a.1.succAbove ≠ {p, q} := by decide +kernel
    exact fun a => Finset.sum_eq_zero fun s _ => if_neg (hn p q hpq a s)
  have hpP : (p, q) ∈ P := by simp [P, hpq]
  have hrest : ∑ x ∈ P.erase (p, q), ∑ r, fiveAngle r.1 x.1 x.2 (α.angle (f r)) =
      ∑ x ∈ P.erase (p, q), ∑ a, fiveAngle a.1 x.1 x.2 (β.angle (g a)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    have hlt : x.1 < x.2 := (Finset.mem_filter.1 hx).2
    refine h _ _ hlt.ne fun he => hne ?_
    have : ∀ i j p q : Fin 5, i < j → p < q → ({i, j} : Finset (Fin 5)) = {p, q} →
        (i, j) = (p, q) := by decide +kernel
    exact this _ _ _ _ hlt hpq he
  have hX := Finset.add_sum_erase P
    (fun x => ∑ r, fiveAngle r.1 x.1 x.2 (α.angle (f r))) hpP
  have hY := Finset.add_sum_erase P
    (fun x => ∑ a, fiveAngle a.1 x.1 x.2 (β.angle (g a))) hpP
  simp only [hrest, hzero, Finset.sum_const_zero, zero_add] at hX hY
  rw [hY, Finset.sum_comm, Finset.sum_comm (s := P)] at hX
  simp only [hsum, Shape.sum_angle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hX
  have hc : ∀ p q : Fin 5, p < q →
      Fintype.card {a : Fin 5 // a ≠ p ∧ a ≠ q} = 3 ∧
        Fintype.card {a : Fin 5 // a = p ∨ a = q} = 2 := by decide
  rw [(hc p q hpq).1, (hc p q hpq).2] at hX
  push_cast at hX
  linarith

/-- A 3-2 move removes one edge, which is internal and balanced; the others are the edges of the
new triangulation, with the same weights. -/
theorem isThreeTwoMove_edge {α : X.Shape} {β : Y.Shape} {ℓ ℓ' : ℝ}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (h : α.IsThreeTwoMove β ℓ ℓ' B) :
    ∃ (e : X.Edge) (f : Y.Edge → X.Edge), X.IsInternalEdge e ∧ α.weight e = 2 * Real.pi ∧
      Function.Injective f ∧ Set.range f = {e}ᶜ ∧ ∀ d, α.weight (f d) = β.weight d :=
  h.exists_edge

/-- A 3-2 move keeps the division of the boundary into outgoing and incoming faces. -/
theorem isThreeTwoMove_sideSign {α : X.Shape} {β : Y.Shape} {ℓ ℓ' : ℝ}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (h : α.IsThreeTwoMove β ℓ ℓ' B) (s : X.BoundaryFace) :
    Y.sideSign (B s).1 = X.sideSign s.1 := by
  obtain ⟨D, σ, hX, hY, -⟩ := h.exists_data
  have key : ∀ (r c : Fin 5) (k l : Fin 4), r.succAbove k = c → c.succAbove l = r →
      ∀ σ : ℤˣ, (-1) ^ (l : ℕ) * (σ * (-1) ^ (c : ℕ)) = (-1) ^ (k : ℕ) * (-σ * (-1) ^ (r : ℕ)) := by
    decide +kernel
  rcases (D.corr_iff _ _).1 (D.corr_boundary s) with
    ⟨r, c, k, l, hk, hl, hs, hs'⟩ | ⟨o, i, hs, hs'⟩
  · rw [hs, hs', sideSign, sideSign, hX, hY]
    exact key _ _ _ _ hk hl σ
  · rw [hs, hs', sideSign, sideSign, D.sign_rest]

/-- A 3-2 move loses exactly one tetrahedron. -/
theorem isThreeTwoMove_card {α : X.Shape} {β : Y.Shape} {ℓ ℓ' : ℝ}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (h : α.IsThreeTwoMove β ℓ ℓ' B) :
    Nat.card X.Tet = Nat.card Y.Tet + 1 := by
  obtain ⟨Rest, p, q, σ, u, v, hpq, -⟩ := h
  have : Finite Rest := Finite.of_injective (fun o => u (.inr o)) fun a b h => by simpa using h
  have key : ∀ p q : Fin 5, p < q →
      Fintype.card {a : Fin 5 // a ≠ p ∧ a ≠ q} = 3 ∧
        Fintype.card {a : Fin 5 // a = p ∨ a = q} = 2 := by decide
  rw [← Nat.card_congr u, ← Nat.card_congr v, Nat.card_sum, Nat.card_sum,
    Nat.card_eq_fintype_card (α := {a : Fin 5 // a ≠ p ∧ a ≠ q}),
    Nat.card_eq_fintype_card (α := {a : Fin 5 // a = p ∨ a = q}), (key p q hpq).1, (key p q hpq).2]
  omega

/-- The angles of the two tetrahedra of the bipyramid as sums of those of the three. -/
def twoAngles (w : Fin 3 → Fin 3 → ℝ) : Fin 2 → Fin 3 → ℝ :=
  ![![w 0 0 + w 1 0, w 1 1 + w 2 2, w 0 2 + w 2 0], ![w 1 0 + w 2 0, w 0 2 + w 1 1, w 0 0 + w 2 2]]

/-- The sums at the nine edges of the bipyramid agree exactly for these angles. -/
theorem eq_twoAngles_iff {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ t, ∑ j, w t j = Real.pi)
    (hw' : w 0 1 + w 1 2 + w 2 1 = 2 * Real.pi) (v : Fin 2 → Fin 3 → ℝ) :
    (∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {1, 3} →
      ∑ r, fiveAngle r.1 i j (w (threeIndex r)) = ∑ a, fiveAngle a.1 i j (v (twoIndex a))) ↔
      v = twoAngles w := by
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  rw [Fin.sum_univ_three] at h0 h1 h2
  simp_rw [← threeIndex.symm.sum_comp, ← twoIndex.symm.sum_comp, Equiv.apply_symm_apply,
    Fin.sum_univ_three, Fin.sum_univ_two]
  change (∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {1, 3} →
      fiveAngle 0 i j (w 0) + fiveAngle 2 i j (w 1) + fiveAngle 4 i j (w 2) =
        fiveAngle 1 i j (v 0) + fiveAngle 3 i j (v 1)) ↔ _
  constructor
  · intro h
    have e1 := h 3 4 (by decide) (by decide)
    have e2 := h 0 3 (by decide) (by decide)
    have e3 := h 2 3 (by decide) (by decide)
    have e4 := h 0 1 (by decide) (by decide)
    have e5 := h 1 4 (by decide) (by decide)
    have e6 := h 1 2 (by decide) (by decide)
    simp +decide [fiveAngle, sum_six, index01, index02, index03, index12, index13, index23]
      at e1 e2 e3 e4 e5 e6
    funext b k
    fin_cases b <;> fin_cases k <;> simp [twoAngles] <;> linarith
  · rintro rfl i j hij hpq
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact absurd (by decide) hpq
      | (simp +decide [fiveAngle, sum_six, index01, index02, index03, index12, index13, index23,
          twoAngles]; try linarith)

set_option synthInstance.maxSize 1024 in
/-- A shape of the three tetrahedra with the edge `13` balanced is carried to exactly one leveled
shape of the two. -/
theorem bipyramid_existsUnique (α : threeBipyramid.Shape)
    (hα : α.angle 0 1 + α.angle 1 2 + α.angle 2 1 = 2 * Real.pi) (ℓ : ℝ) :
    ∃! β : twoBipyramid.Shape × ℝ, α.IsThreeTwoMove β.1 ℓ β.2 bipyramidFaces := by
  have hs := fun t => (Fin.sum_univ_three _).symm.trans (α.sum_angle t)
  have h0 := hs (0 : Fin 3)
  have h1 := hs (1 : Fin 3)
  have h2 := hs (2 : Fin 3)
  let β : twoBipyramid.Shape :=
    { angle := twoAngles α.angle
      angle_pos := fun t j => by
        fin_cases t <;> fin_cases j <;> exact add_pos (α.angle_pos _ _) (α.angle_pos _ _)
      sum_angle := fun t => by
        rw [Fin.sum_univ_three]
        fin_cases t <;> simp [twoAngles] <;> linarith }
  obtain ⟨ℓ', h⟩ : ∃ ℓ', α.IsThreeTwoMove β ℓ ℓ' bipyramidFaces := by
    refine ⟨_, Empty, 1, 3, -1, (Equiv.sumEmpty _ _).trans threeIndex,
      (Equiv.sumEmpty _ _).trans twoIndex, by decide, by decide, by decide, fun o => o.elim,
      by decide, by decide, ?_, ?_, ?_, (eq_twoAngles_iff α.sum_angle hα _).2 rfl, rfl⟩
    · rintro s s' (⟨r, a, k, l, h1, h2, rfl, rfl⟩ | ⟨o, -⟩)
      swap; · exact o.elim
      simp only [IsEmpty.exists_iff, or_false]
      revert h1 h2; revert r a k l
      decide
    · intro s
      simp only [IsEmpty.exists_iff, or_false]
      revert s
      decide
    · exact threeTwo_balanced α β (by decide) _ _ ((eq_twoAngles_iff α.sum_angle hα _).2 rfl)
  refine ⟨(β, ℓ'), h, fun β' h' => Prod.ext ?_
    ((bipyramid_pentagon_phase α h').trans (bipyramid_pentagon_phase α h).symm)⟩
  obtain ⟨Rest, p, q, σ, u, v, hpq, -, -, -, hg, hg', -, -, -, h9, -⟩ := h'
  have key : ∀ p q : Fin 5, p < q → ∀ f : {a : Fin 5 // a ≠ p ∧ a ≠ q} → Fin 3,
      (∀ (r r' : {a : Fin 5 // a ≠ p ∧ a ≠ q}) (k l : Fin 4),
        r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
          threeBipyramid.partner (f r, k) = (f r', l)) → p = 1 ∧ q = 3 := by
    decide +kernel
  obtain ⟨rfl, rfl⟩ := key p q hpq (fun r => u (.inl r)) hg
  have key3 : ∀ f : {a : Fin 5 // a ≠ 1 ∧ a ≠ 3} → Fin 3,
      (∀ (r r' : {a : Fin 5 // a ≠ 1 ∧ a ≠ 3}) (k l : Fin 4),
        r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
          threeBipyramid.partner (f r, k) = (f r', l)) → ∀ r, f r = threeIndex r := by
    decide +kernel
  have key2 : ∀ g : {a : Fin 5 // a = 1 ∨ a = 3} → Fin 2,
      (∀ (a a' : {a : Fin 5 // a = 1 ∨ a = 3}) (k l : Fin 4),
        a.1.succAbove k = a'.1 → a'.1.succAbove l = a.1 →
          twoBipyramid.partner (g a, k) = (g a', l)) → ∀ a, g a = twoIndex a := by
    decide +kernel
  simp only [key3 (fun r => u (.inl r)) hg, key2 (fun a => v (.inl a)) hg'] at h9
  have he : β'.1.angle = β.angle := (eq_twoAngles_iff α.sum_angle hα _).1 h9
  obtain ⟨⟨w, _, _⟩, _⟩ := β'
  obtain rfl : w = _ := he
  rfl

/-! ## Moves in larger triangulations -/

open MoveEdges in
/-- In a 3-2 move the edges of the new triangulation are those of the old one but the edge around
which the three tetrahedra lie, with the same weights, whatever is glued to the bipyramid. -/
theorem isThreeTwoMove_edges {α : X.Shape} {β : Y.Shape} {ℓ ℓ' : ℝ}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (h : α.IsThreeTwoMove β ℓ ℓ' B) :
    ∃ (e : X.Edge) (f : Y.Edge → X.Edge), Function.Injective f ∧ Set.range f = {e}ᶜ ∧
      X.IsInternalEdge e ∧ α.weight e = 2 * Real.pi ∧ (∀ d, β.weight d = α.weight (f d)) ∧
      ∀ (s : X.BoundaryFace) (x y : TetEdge) (i j : Fin 3),
        x.1 = {s.1.2.succAbove i, s.1.2.succAbove j} →
          y.1 = {(B s).1.2.succAbove i, (B s).1.2.succAbove j} →
            f (Y.edge (B s).1.1 y) = X.edge s.1.1 x := by
  classical
  obtain ⟨Rest, p, q, σ, u, v, hpq, -, -, hrest, hu, hv, hC, hB, hbal, hnine, -⟩ := h
  have : Finite Rest := Finite.of_injective (fun o => u (.inr o)) fun a b h => by simpa using h
  have : Fintype Rest := Fintype.ofFinite _
  have hu : Glued u := hu
  have hv : Glued v := hv
  have hC : ∀ s s', Outer u v s s' → (X.partner s = s → Y.partner s' = s') ∧
    (X.partner s ≠ s → Y.partner s' ≠ s' ∧ Outer u v (X.partner s) (Y.partner s')) := hC
  have hXY : ∀ {x x' : X.Tet × TetEdge} {y y' : Y.Tet × TetEdge}, place v y = place u x →
      place v y' = place u x' →
        (Y.edge y.1 y.2 = Y.edge y'.1 y'.2 ↔ X.edge x.1 x.2 = X.edge x'.1 x'.2) :=
    fun h h' => ⟨edge_eq_of_edge_eq (fun a => by tauto) hv hu (fun s' s hs hne =>
        have hne' : X.partner s ≠ s := fun e => hne ((hC s s' hs.symm).1 e)
        ⟨hne', ((hC s s' hs.symm).2 hne').2.symm⟩) h.symm h'.symm,
      edge_eq_of_edge_eq (fun a => by tauto) hu hv (fun s s' hs => (hC s s' hs).2) h h'⟩
  have key : ∀ p q : Fin 5, p < q →
      (∀ (a : {a : Fin 5 // a = p ∨ a = q}) (s : TetEdge), s.1.image a.1.succAbove ≠ {p, q} ∧
        ∃ (r : {a : Fin 5 // a ≠ p ∧ a ≠ q}) (s' : TetEdge),
          s'.1.image r.1.succAbove = s.1.image a.1.succAbove) ∧
      (∀ (r : {a : Fin 5 // a ≠ p ∧ a ≠ q}) (s : TetEdge), s.1.image r.1.succAbove ≠ {p, q} →
        ∃ (a : {a : Fin 5 // a = p ∨ a = q}) (s' : TetEdge),
          s'.1.image a.1.succAbove = s.1.image r.1.succAbove) ∧
      ∃ (r : {a : Fin 5 // a ≠ p ∧ a ≠ q}) (s : TetEdge), s.1.image r.1.succAbove = {p, q} := by
    decide +kernel
  obtain ⟨hY, hX, r₀, s₀, h₀⟩ := key p q hpq
  have hYne : ∀ y, place v y ≠ .inl {p, q} := by
    rintro ⟨t, s⟩
    obtain ⟨a | o, rfl⟩ := v.surjective t
    · rw [place_inl]
      exact fun e => (hY a s).1 (Sum.inl_injective e)
    · simp
  have hYX : ∀ y, ∃ x, place v y = place u x := by
    rintro ⟨t, s⟩
    obtain ⟨a | o, rfl⟩ := v.surjective t
    · obtain ⟨r, s', h⟩ := (hY a s).2
      exact ⟨(u (.inl r), s'), by rw [place_inl, place_inl, h]⟩
    · exact ⟨(u (.inr o), s), by rw [place_inr, place_inr]⟩
  have hXY' : ∀ x, place u x ≠ .inl {p, q} → ∃ y, place v y = place u x := by
    rintro ⟨t, s⟩ hne
    obtain ⟨r | o, rfl⟩ := u.surjective t
    · rw [place_inl] at hne ⊢
      obtain ⟨a, s', h⟩ := hX r s fun e => hne (congrArg Sum.inl e)
      exact ⟨(v (.inl a), s'), by rw [place_inl, h]⟩
    · exact ⟨(v (.inr o), s), by rw [place_inr, place_inr]⟩
  have hpiv : ∀ x : X.Tet × TetEdge,
      X.edge x.1 x.2 = X.edge (u (.inl r₀)) s₀ ↔ place u x = .inl {p, q} := by
    have hx₀ : place u (u (.inl r₀), s₀) = .inl {p, q} := by rw [place_inl, h₀]
    refine fun x => ⟨fun he => ?_, fun hx => edge_eq_of_place hu (hx.trans hx₀.symm)⟩
    by_contra hne
    obtain ⟨y, hy⟩ := hXY' x hne
    obtain ⟨y', hy', -⟩ : Y.edge y.1 y.2 ∈ edgesAt v (place u (u (.inl r₀), s₀)) :=
      edgesAt_eq (x' := (u (.inl r₀), s₀)) (fun a => by tauto) hu hv
        (fun s s' hs => (hC s s' hs).2) he ▸ ⟨y, hy, rfl⟩
    exact hYne y' (hy'.trans hx₀)
  choose g hg using hYX
  let f : Y.Edge → X.Edge := fun d => X.edge (g d.out).1 (g d.out).2
  have hf : ∀ {x : X.Tet × TetEdge} {y : Y.Tet × TetEdge}, place v y = place u x →
      f (Y.edge y.1 y.2) = X.edge x.1 x.2 := fun {x y} hxy =>
    (hXY (hg _) hxy).1 (Quot.out_eq (Y.edge y.1 y.2))
  refine ⟨X.edge (u (.inl r₀)) s₀, f, fun d d' hd => ?_, ?_, ?_, ?_, fun d => ?_, ?_⟩
  · have h := (hXY (hg d.out) (hg d'.out)).2 hd
    exact (Quot.out_eq d).symm.trans (h.trans (Quot.out_eq d'))
  · ext E
    obtain ⟨x, rfl⟩ : ∃ x : X.Tet × TetEdge, X.edge x.1 x.2 = E := Quot.exists_rep E
    rw [Set.mem_compl_singleton_iff]
    constructor
    · rintro ⟨d, hd⟩ he
      exact hYne _ ((hg d.out).trans ((hpiv _).1 (hd.trans he)))
    · intro hne
      obtain ⟨y, hy⟩ := hXY' x fun h => hne ((hpiv x).2 h)
      exact ⟨_, hf hy⟩
  · intro t i s ht hi he
    have hp := (hpiv (t, s)).1 he
    obtain ⟨r | o, rfl⟩ := u.surjective t
    · rw [place_inl] at hp
      have hp := Sum.inl_injective hp
      have hmem : r.1.succAbove i ∉ ({p, q} : Finset (Fin 5)) := fun h => by
        rw [← hp, Finset.mem_image] at h
        obtain ⟨k, hk, hk'⟩ := h
        exact hi (Fin.succAbove_right_injective hk' ▸ hk)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne r.1 i).symm
      have h := (hu r ⟨_, hmem⟩ i l rfl hl).symm.trans ht
      exact Fin.succAbove_ne r.1 i
        (congrArg Subtype.val (Sum.inl_injective (u.injective (congrArg Prod.fst h))))
    · simp at hp
  · rw [weight_eq_sum_places u α (W := fun z => z = .inl {p, q}) hpiv, ← hbal]
    simp [fiveAngle]
  · have hβ : ∀ y : Y.Tet × TetEdge, Y.edge y.1 y.2 = d ↔ d ∈ edgesAt v (place v y) := fun y =>
      ⟨fun h => ⟨y, rfl, h⟩, fun ⟨y', h, h'⟩ => (edge_eq_of_place hv h.symm).trans h'⟩
    have hα : ∀ x : X.Tet × TetEdge, X.edge x.1 x.2 = f d ↔ d ∈ edgesAt v (place u x) := by
      refine fun x => ⟨fun h => ?_, fun ⟨y, h, h'⟩ => by rw [← h', hf h]⟩
      obtain ⟨y, hy⟩ := hXY' x fun hx =>
        hYne d.out ((hg _).trans ((hpiv _).1 (h.symm.trans ((hpiv x).2 hx))))
      exact ⟨y, hy, ((hXY hy (hg d.out)).2 h).trans (Quot.out_eq d)⟩
    rw [weight_eq_sum_places v β (W := fun z => d ∈ edgesAt v z) hβ,
      weight_eq_sum_places u α (W := fun z => d ∈ edgesAt v z) hα]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : d ∈ edgesAt v (.inl w)
      · rw [if_pos hw, if_pos hw]
        obtain ⟨⟨t, s⟩, hy, -⟩ := hw
        obtain ⟨a | o, rfl⟩ := v.surjective t
        · rw [place_inl] at hy
          obtain rfl := Sum.inl_injective hy
          obtain ⟨i, j, hij, hw⟩ := Finset.card_eq_two.1
            ((Finset.card_image_of_injective s.1 Fin.succAbove_right_injective).trans s.2)
          have h := hnine i j hij (hw ▸ (hY a s).1)
          rw [hw]
          exact h.symm
        · simp at hy
      · rw [if_neg hw, if_neg hw]
    · exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun s _ => by
        rw [(hrest o).2]
  · intro s x y i j hx hy
    exact hf (place_eq_of_outer (hB s) hx hy)

/-- A 3-2 move loses exactly one edge. -/
theorem isThreeTwoMove_card_edge {α : X.Shape} {β : Y.Shape} {ℓ ℓ' : ℝ}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (h : α.IsThreeTwoMove β ℓ ℓ' B) :
    Nat.card X.Edge = Nat.card Y.Edge + 1 := by
  obtain ⟨e, f, hf, hr, -⟩ := isThreeTwoMove_edges h
  rw [Nat.card_congr (Equiv.ofInjective f hf), hr, Nat.card_coe_set_eq, add_comm,
    ← Set.ncard_singleton e, Set.ncard_add_ncard_compl]

/-- The complement of the trefoil by three tetrahedra: the bipyramid `threeBipyramid` with its
faces glued in pairs. -/
@[reducible] def trefoilThree : OrderedTriangulation where
  Tet := Fin 3
  sign := ![1, 1, 1]
  partner := fun (t, i) =>
    (![![(2, 3), (1, 0), (2, 1), (2, 0)], ![(0, 1), (1, 2), (1, 1), (2, 2)],
      ![(0, 3), (0, 2), (1, 3), (0, 0)]] : Fin 3 → Fin 4 → Fin 3 × Fin 4) t i
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- The same bipyramid with its faces glued in other pairs. -/
@[reducible] def otherThree : OrderedTriangulation where
  Tet := Fin 3
  sign := ![1, 1, 1]
  partner := fun (t, i) =>
    (![![(2, 1), (1, 0), (2, 3), (2, 0)], ![(0, 1), (1, 2), (1, 1), (2, 2)],
      ![(0, 3), (0, 0), (1, 3), (0, 2)]] : Fin 3 → Fin 4 → Fin 3 × Fin 4) t i
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

open MoveEdges in
/-- A 3-2 move may be made before or after a gluing: if corresponding faces are glued on both
sides, then the triangulations that are glued differ by the same move. -/
theorem isThreeTwoMove_gluing {X' Y' : OrderedTriangulation} {α : X.Shape} {β : Y.Shape}
    {α' : X'.Shape} {β' : Y'.Shape} {ℓ ℓ' : ℝ} {B : X.BoundaryFace ≃ Y.BoundaryFace}
    {e : X.Tet ≃ X'.Tet} {e' : Y.Tet ≃ Y'.Tet} (h : α.IsThreeTwoMove β ℓ ℓ' B)
    (hα : α.IsGluing α' e) (hβ : β.IsGluing β' e')
    (hB : ∀ s t : X.BoundaryFace, X'.partner (e s.1.1, s.1.2) = (e t.1.1, t.1.2) ↔
      Y'.partner (e' (B s).1.1, (B s).1.2) = (e' (B t).1.1, (B t).1.2))
    (B' : X'.BoundaryFace ≃ Y'.BoundaryFace)
    (hB' : ∀ s, hβ.boundaryFace (B' s) = B (hα.boundaryFace s)) :
    α'.IsThreeTwoMove β' ℓ ℓ' B' := by
  obtain ⟨Rest, p, q, σ, u, v, hpq, hX, hY, hrest, hu, hv, hC, hBC, hbal, hnine, hl⟩ := h
  have hC : ∀ s s', Outer u v s s' → (X.partner s = s → Y.partner s' = s') ∧
    (X.partner s ≠ s → Y.partner s' ≠ s' ∧ Outer u v (X.partner s) (Y.partner s')) := hC
  have hBC : ∀ s : X.BoundaryFace, Outer u v s.1 (B s).1 := hBC
  have hout : ∀ {s : X.Tet × Fin 4} {s' : Y.Tet × Fin 4},
      Outer (u.trans e) (v.trans e') (e s.1, s.2) (e' s'.1, s'.2) ↔ Outer u v s s' := by
    simp [Outer, Prod.ext_iff]
  have hdiff : ∀ t, X'.cyclicDiff (e t) (α'.angle (e t)) = X.cyclicDiff t (α.angle t) := fun t => by
    funext j
    rw [cyclicDiff, cyclicDiff, (hα.1 t).1, (hα.1 t).2]
  refine ⟨Rest, p, q, σ, u.trans e, v.trans e', hpq, fun r => (hα.1 _).1.trans (hX r),
    fun a => (hβ.1 _).1.trans (hY a), fun o => ?_, fun r r' k l hk hl => ?_,
    fun a a' k l hk hl => ?_, ?_, fun s => ?_, ?_, fun i j hij hne => ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [(hα.1 _).1, (hβ.1 _).1, (hα.1 _).2, (hβ.1 _).2]
    exact hrest o
  · have h := hu r r' k l hk hl
    refine (hα.2 (u (.inl r), k) fun he => Fin.succAbove_ne r.1 k ?_).trans (by rw [h]; rfl)
    rw [hk, Sum.inl_injective (u.injective (congrArg Prod.fst (h.symm.trans he)))]
  · have h := hv a a' k l hk hl
    refine (hβ.2 (v (.inl a), k) fun he => Fin.succAbove_ne a.1 k ?_).trans (by rw [h]; rfl)
    rw [hk, Sum.inl_injective (v.injective (congrArg Prod.fst (h.symm.trans he)))]
  · intro s s' hs
    obtain ⟨t, rfl⟩ := (e.prodCongr (Equiv.refl (Fin 4))).surjective s
    obtain ⟨t', rfl⟩ := (e'.prodCongr (Equiv.refl (Fin 4))).surjective s'
    have hs := hout.1 hs
    by_cases ht : X.partner t = t
    · have hBt : (B ⟨t, ht⟩).1 = t' := (hBC ⟨t, ht⟩).right_unique hs
      constructor
      · intro h
        have h := (hB ⟨t, ht⟩ ⟨t, ht⟩).1 h
        rw [hBt] at h
        exact h
      · intro hne
        obtain ⟨w, hw⟩ := (e.prodCongr (Equiv.refl (Fin 4))).surjective
          (X'.partner (e t.1, t.2))
        have hw' : X.partner w = w := by
          by_contra hw'
          have h := hα.2 w hw'
          change (e w.1, w.2) = _ at hw
          rw [hw, X'.partner_involutive] at h
          have h : t = X.partner w := (e.prodCongr (Equiv.refl (Fin 4))).injective h
          rw [h, X.partner_involutive] at ht
          exact hw' ht.symm
        have h := (hB ⟨t, ht⟩ ⟨w, hw'⟩).1 hw.symm
        rw [hBt] at h
        refine ⟨fun h' => hne ?_, ?_⟩
        · have h' := (e'.prodCongr (Equiv.refl (Fin 4))).injective (h'.symm.trans h)
          rw [← hBt] at h'
          have h' := congrArg Subtype.val (B.injective (Subtype.ext h'))
          subst h'
          exact hw.symm
        · change Outer _ _ (X'.partner (e t.1, t.2)) (Y'.partner (e' t'.1, t'.2))
          rw [h, ← hw]
          exact hout.2 (hBC ⟨w, hw'⟩)
    · obtain ⟨h1, h2⟩ := (hC t t' hs).2 ht
      have hX := hα.2 t ht
      have hY := hβ.2 t' h1
      refine ⟨fun h => (ht ?_).elim, fun _ => ⟨fun h => h1 ?_, ?_⟩⟩
      · exact (e.prodCongr (Equiv.refl (Fin 4))).injective (hX.symm.trans h)
      · exact (e'.prodCongr (Equiv.refl (Fin 4))).injective (hY.symm.trans h)
      · change Outer _ _ (X'.partner (e t.1, t.2)) (Y'.partner (e' t'.1, t'.2))
        rw [hX, hY]
        exact hout.2 h2
  · have h := hout.2 (hBC (hα.boundaryFace s))
    rw [← hB' s] at h
    have h : Outer (u.trans e) (v.trans e') s.1 (B' s).1 := by
      simpa [Shape.IsGluing.boundaryFace] using h
    exact h
  · simp only [Equiv.trans_apply, (hα.1 _).2]
    exact hbal
  · simp only [Equiv.trans_apply, (hα.1 _).2, (hβ.1 _).2]
    exact hnine i j hij hne
  · simp only [Equiv.trans_apply, hdiff]
    exact hl

/-- A 3-2 move in a closed triangulation: it gives the ideal triangulation of the complement of the
trefoil by two tetrahedra. -/
theorem trefoil_isThreeTwoMove (ℓ : ℝ) :
    ∃ B, Shape.IsThreeTwoMove (X := trefoilThree) (Y := trefoil)
      ⟨threeShape.angle, threeShape.angle_pos, threeShape.sum_angle⟩
      ⟨twoShape.angle, twoShape.angle_pos, twoShape.sum_angle⟩ ℓ (ℓ - 1 / 18) B := by
  have : IsEmpty trefoilThree.BoundaryFace := ⟨by decide⟩
  have : IsEmpty trefoil.BoundaryFace := ⟨by decide⟩
  exact ⟨Equiv.equivOfIsEmpty _ _, isThreeTwoMove_gluing (bipyramid_isThreeTwoMove ℓ)
    (e := Equiv.refl (Fin 3)) (e' := Equiv.refl (Fin 2)) ⟨fun t => ⟨rfl, rfl⟩, by decide⟩
    ⟨fun t => ⟨rfl, rfl⟩, by decide⟩ (by decide) _ isEmptyElim⟩

/-- The class of an edge of a tetrahedron in `otherThree`. -/
def otherThreeClass : Fin 3 → Finset (Fin 4) → Fin 4 :=
  fun t s => if t = 1 ∧ s = {0, 3} then (0 : Fin 4)
    else if s = (![{0, 2}, {1, 2}, {1, 3}] : Fin 3 → Finset (Fin 4)) t then 1
    else if s ∈ (![[{0, 1}, {1, 3}], [{0, 1}, {0, 2}], [{0, 1}, {0, 3}, {1, 2}]] :
      Fin 3 → List (Finset (Fin 4))) t then 2 else 3

/-- How the faces of the bipyramid are glued matters: glued in other pairs, the same three
tetrahedra do not give the complement of the trefoil. -/
theorem otherThree_not_isThreeTwoMove (α : otherThree.Shape) (β : trefoil.Shape) (ℓ ℓ' : ℝ)
    (B : otherThree.BoundaryFace ≃ trefoil.BoundaryFace) : ¬ α.IsThreeTwoMove β ℓ ℓ' B := by
  intro h
  have hX : 4 ≤ Nat.card otherThree.Edge := by
    rw [← Nat.card_fin 4]
    refine Nat.card_le_card_of_injective (fun i : Fin 4 =>
      otherThree.edge ((![1, 0, 0, 0] : Fin 4 → Fin 3) i) (![e03, e02, e01, e03] i))
      fun i j hij => ?_
    have h := eq_of_edge_eq (X := otherThree) otherThreeClass
      (by unfold otherThreeClass; decide) hij
    clear hij
    revert h
    unfold otherThreeClass
    revert i j
    decide
  have hY : Nat.card trefoil.Edge ≤ 2 := by
    rw [← Nat.card_fin 2]
    refine Nat.card_le_card_of_surjective (fun i : Fin 2 => trefoil.edge 0 (![e01, e03] i)) ?_
    rintro ⟨t, s⟩
    change ∃ i : Fin 2, trefoil.edge 0 _ = trefoil.edge t s
    simp only [trefoil_edge_eq_iff]
    revert t s
    unfold trefoilClass
    decide
  have := isThreeTwoMove_card_edge h
  omega

end QuantumTeichmuller.OrderedTriangulation

/-! ## Short forms of long tests -/

namespace Supplements.LeveledMoves

open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation

variable {X Y : OrderedTriangulation} {α : X.Shape} {β : Y.Shape}

/-- A positive and a negative tetrahedron do not glue to the complement of the trefoil. -/
theorem trefoil_not_isGluing (α : (tetrahedron 1).Shape) (β : (tetrahedron (-1)).Shape)
    (γ : trefoil.Shape)
    (e : ((tetrahedron 1).disjointUnion (tetrahedron (-1))).Tet ≃ trefoil.Tet) :
    ¬ (α.disjointUnion β).IsGluing γ e :=
  (trefoil_isGluing α α).2 β γ e

/-- The angles of the two tetrahedra of the bipyramid, as sums of angles of the three. -/
def movedAngle (α : threeBipyramid.Shape) : Fin 2 → Fin 3 → ℝ :=
  ![![α.angle 0 0 + α.angle 1 0, α.angle 1 1 + α.angle 2 2, α.angle 0 2 + α.angle 2 0],
    ![α.angle 1 0 + α.angle 2 0, α.angle 0 2 + α.angle 1 1, α.angle 0 0 + α.angle 2 2]]

/-- The 3-2 move of the bipyramid is the map of p.7: it is defined where the angles at the edge `13`
have the sum `2π`. -/
theorem bipyramid_isThreeTwoMove_iff_movedAngle (α : threeBipyramid.Shape) (β : twoBipyramid.Shape)
    (ℓ ℓ' : ℝ) : α.IsThreeTwoMove β ℓ ℓ' bipyramidFaces ↔
      α.angle 0 1 + α.angle 1 2 + α.angle 2 1 = 2 * Real.pi ∧ β.angle = movedAngle α ∧
      ℓ' = ℓ - 1 / 3 * ((α.angle 0 2 + α.angle 1 0 + α.angle 2 2) / Real.pi - 1 / 2) := by
  rw [bipyramid_isThreeTwoMove_iff, ← and_assoc (a := β.angle 0 = _)]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun h => funext fun i => by fin_cases i <;> [exact h.1; exact h.2], fun h => by
      rw [h]
      exact ⟨rfl, rfl⟩⟩

/-- The function `χ` of the variables of a disjoint union is the product of `φ` and `ψ`. -/
def IsProduct (φ : SchwartzMap (X.BoundaryFace → ℝ) ℂ) (ψ : SchwartzMap (Y.BoundaryFace → ℝ) ℂ)
    (χ : SchwartzMap ((X.disjointUnion Y).BoundaryFace → ℝ) ℂ) : Prop :=
  ∀ z, χ z = φ (fun s => z (boundaryFaceSum X Y (.inl s))) *
    ψ (fun s => z (boundaryFaceSum X Y (.inr s)))

/-- In a disjoint union levels add and values multiply. -/
theorem leveledPartitionFunction_disjointUnion {b : ℂ} {Q : ℝ} (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) (hX : X.IsAdmissible) (hY : Y.IsAdmissible) (ℓ ℓ' : ℝ)
    {φ : SchwartzMap (X.BoundaryFace → ℝ) ℂ} {ψ : SchwartzMap (Y.BoundaryFace → ℝ) ℂ}
    {χ : SchwartzMap ((X.disjointUnion Y).BoundaryFace → ℝ) ℂ} (h : IsProduct φ ψ χ) :
    leveledPartitionFunction b (α.disjointUnion β) (ℓ + ℓ') χ =
      leveledPartitionFunction b α ℓ φ * leveledPartitionFunction b β ℓ' ψ := by
  simp only [leveledPartitionFunction, partitionFunction_disjointUnion hQ hb hX hY α β φ ψ χ h]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

open Classical in
/-- The functions `ψ n` are `φ` times Gaussians that shrink to `δ`, of the differences of the
variables that a gluing identifies. -/
def IsApproximation {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e)
    (φ : SchwartzMap (Y.BoundaryFace → ℝ) ℂ) (ψ : ℕ → SchwartzMap (X.BoundaryFace → ℝ) ℂ) : Prop :=
  ∀ n x, ψ n x = φ (fun s => x (h.boundaryFace s)) *
    ∏ s : X.BoundaryFace, ∏ s' : X.BoundaryFace,
      if s ≠ s' ∧ X.sideSign s.1 = 1 ∧ Y.partner (e s.1.1, s.1.2) = (e s'.1.1, s'.1.2)
      then (((n + 1 : ℝ) * Real.exp
        (-Real.pi * (((n + 1) * (x s - x s')) ^ 2 + (x s / (n + 1)) ^ 2)) : ℝ) : ℂ)
      else 1

/-- A gluing keeps the level and integrates over the variables that it identifies. -/
theorem tendsto_leveledPartitionFunction {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : X.IsAdmissible) (hY : Y.IsAdmissible) {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e) (ℓ : ℝ)
    {φ : SchwartzMap (Y.BoundaryFace → ℝ) ℂ} {ψ : ℕ → SchwartzMap (X.BoundaryFace → ℝ) ℂ}
    (hψ : IsApproximation h φ ψ) :
    Filter.Tendsto (fun n => leveledPartitionFunction b α ℓ (ψ n)) Filter.atTop
      (nhds (leveledPartitionFunction b β ℓ φ)) :=
  (partitionFunction_gluing hQ hb hX hY h φ ψ hψ).const_mul _

end Supplements.LeveledMoves

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
