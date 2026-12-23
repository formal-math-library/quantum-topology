import Canon.Quantum.KitaevModel
import Canon.Lemmas.Quantum.KitaevModel
import Canon.Lemmas.Quantum.KitaevSphere
import Canon.Lemmas.Quantum.QuantumDoubleZ2
import Canon.FiniteGauge.StateSum
import Canon.Quantum.SiteOperator
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation

/-!
# Tests for Kitaev's quantum double model

Conventions, on one edge and one triangle:

* `act_apply_vertex_zero`, `act_apply_vertex_one`, `act_apply_vertex_zero_of_rev`,
  `act_apply_vertex_one_of_rev`, `act_apply_of_notMem`: a gauge transformation by `h` at a vertex
  multiplies the label of an edge leaving the vertex by `h` on the left and the label of an edge
  arriving at it by `h⁻¹` on the right, and keeps the labels of the edges that do not contain the
  vertex.
* `holonomy_of_sign_eq_one`, `holonomy_of_sign_eq_neg_one`: the holonomy around a triangle with
  vertices `0 < 1 < 2` whose edges run upwards is `g₀₁ g₁₂ g₀₂⁻¹` when the triangle is positive
  and `g₀₂ g₁₂⁻¹ g₀₁⁻¹` when it is negative.
* `holonomy_eq_one_iff_start_one`, `holonomy_eq_one_iff_start_two`,
  `holonomy_eq_one_iff_orientation`: whether the holonomy is trivial depends neither on the vertex
  where the way around the triangle starts nor on the orientation.
* `act_update_rev`, `holonomy_update_rev`: reversing an edge and inverting its label changes
  neither the gauge transformations nor the holonomies.

The operators:

* `gaugeOp_single`, `gaugeOp_one_eq`, `gaugeOp_mul_eq`, `star_gaugeOp_mul_self`: `L_h(v)` permutes
  the basis vectors by the gauge transformation, and `h ↦ L_h(v)` is a unitary representation of
  the group.
* `sum_vertexTerm_single`, `vertexTerm_isIdempotentElem`, `vertexTerm_isSelfAdjoint`,
  `vertexTerm_apply_eq_self_iff_gaugeOp`: `A(v)` is an average, and the orthogonal projection onto
  the vectors fixed by all `L_h(v)`.
* `faceTerm_single_of_holonomy`, `faceTerm_single_of_holonomy_ne`, `faceTerm_isIdempotentElem`,
  `faceTerm_isSelfAdjoint`: `B(f)` is the orthogonal projection onto the span of the labellings
  with trivial holonomy around `f`.
* `vertexTerm_commute`, `faceTerm_commute`, `vertexTerm_commute_faceTerm`: all the terms commute.

The Hamiltonian:

* `hamiltonian_isSelfAdjoint`: it is Hermitian.
* `mem_groundSpace_iff`, `groundEnergy_eq`: the ground states are the common fixed vectors of all
  the terms, with energy minus the number of vertices and triangles.
* `hamiltonian_unit`: for the trivial group the Hamiltonian is that number times `-1`.
* `single_notMem_groundSpace`: no basis vector is a ground state when the group is not trivial.
* `hamiltonian_zmod_two`: for the group of order two it is the toric code, with the projections
  `(1 + A_v) / 2` and `(1 + B_f) / 2` made from products of Pauli operators.
* `bitsIsometry_hamiltonian_zmod_two`: read on bit strings, it is the quantum-double Hamiltonian
  `Quantum.HamiltonianSchema.toricCode.doubleHamiltonian` of the complex of the triangulation.
* `hamiltonian_update_rev`: reversing an edge conjugates the Hamiltonian by the unitary map that
  inverts the label of this edge, so the choice of the orientations of the edges is harmless.
* `exists_vertexTerm_eq_localOpOn`, `exists_faceTerm_eq_localOpOn`: every term is local, an
  operator on the edges at one vertex or on the three edges of one triangle, tensored with the
  identity on the other edges.
* `forall_holonomy_eq_one_iff_flatColouring`: the labellings with trivial holonomy around every
  triangle are the flat colourings of the Dijkgraaf–Witten state sum.
* `finrank_register`: the space has dimension `|G| ^ E`, one factor of dimension `|G|` for each
  of the `E` edges.
* `groundEnergy_tetrahedron`, `groundSpace_tetrahedron`, `finrank_groundSpace_tetrahedron`: on
  the boundary of the tetrahedron, a sphere, the ground energy is `-8` and the ground state is
  unique, for every finite group.
-/

namespace Quantum

namespace QuantumDoubleTest

open QuantumDouble

section Labellings

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type*} [Group G]

/-- The two vertices of an edge are different. -/
theorem vertex_zero_ne_vertex_one (e : T.Simplex 1) : e.vertex 0 ≠ e.vertex 1 := fun h => by
  have := e.vertex.injective h
  simp at this

/-- On an edge that runs from its smaller vertex, a gauge transformation by `h` at the smaller
vertex multiplies the label by `h` on the left. -/
theorem act_apply_vertex_zero (rev : T.Simplex 1 → Bool) (e : T.Simplex 1) (h : G)
    (x : T.Simplex 1 → G) (hr : rev e = false) : act rev (e.vertex 0) h x e = h * x e := by
  simp [act, tail, hr]

/-- On an edge that runs from its smaller vertex, a gauge transformation by `h` at the larger
vertex multiplies the label by `h⁻¹` on the right. -/
theorem act_apply_vertex_one (rev : T.Simplex 1 → Bool) (e : T.Simplex 1) (h : G)
    (x : T.Simplex 1 → G) (hr : rev e = false) : act rev (e.vertex 1) h x e = x e * h⁻¹ := by
  simp [act, tail, head, hr, (vertex_zero_ne_vertex_one e).symm]

/-- On an edge that runs from its larger vertex, a gauge transformation by `h` at the smaller
vertex multiplies the label by `h⁻¹` on the right. -/
theorem act_apply_vertex_zero_of_rev (rev : T.Simplex 1 → Bool) (e : T.Simplex 1) (h : G)
    (x : T.Simplex 1 → G) (hr : rev e = true) : act rev (e.vertex 0) h x e = x e * h⁻¹ := by
  simp [act, tail, head, hr, vertex_zero_ne_vertex_one e]

/-- On an edge that runs from its larger vertex, a gauge transformation by `h` at the larger
vertex multiplies the label by `h` on the left. -/
theorem act_apply_vertex_one_of_rev (rev : T.Simplex 1 → Bool) (e : T.Simplex 1) (h : G)
    (x : T.Simplex 1 → G) (hr : rev e = true) : act rev (e.vertex 1) h x e = h * x e := by
  simp [act, tail, hr]

/-- A gauge transformation at a vertex keeps the labels of the edges that do not contain it. -/
theorem act_apply_of_notMem (rev : T.Simplex 1 → Bool) (e : T.Simplex 1)
    (v : Fin T.numVertices) (h : G) (x : T.Simplex 1 → G) (hv : v ∉ e.1) :
    act rev v h x e = x e := by
  have hmem : ∀ i, v ≠ e.vertex i := fun i hi =>
    hv (hi ▸ Finset.orderEmbOfFin_mem e.1 e.2.2 i)
  simp [act, tail, head, hmem]

/-- Around a positive triangle with vertices `0 < 1 < 2` whose edges run upwards, the holonomy is
`g₀₁ g₁₂ g₀₂⁻¹`. -/
theorem holonomy_of_sign_eq_one (o : T.Orientation 2) (x : T.Simplex 1 → G) (f : T.Simplex 2)
    (hs : o.sign f = 1) :
    holonomy o (fun _ => false) x f =
      x (f.edge 0 1 (by decide)) * x (f.edge 1 2 (by decide)) *
        (x (f.edge 0 2 (by decide)))⁻¹ := by
  rw [holonomy_eq, if_pos hs]
  simp [upHolonomy, upLabel]

/-- Around a negative triangle with vertices `0 < 1 < 2` whose edges run upwards, the holonomy is
`g₀₂ g₁₂⁻¹ g₀₁⁻¹`: the triangle is run through in the other direction. -/
theorem holonomy_of_sign_eq_neg_one (o : T.Orientation 2) (x : T.Simplex 1 → G)
    (f : T.Simplex 2) (hs : o.sign f = -1) :
    holonomy o (fun _ => false) x f =
      x (f.edge 0 2 (by decide)) * (x (f.edge 1 2 (by decide)))⁻¹ *
        (x (f.edge 0 1 (by decide)))⁻¹ := by
  rw [holonomy_eq, if_neg (by rw [hs]; decide)]
  simp [upHolonomy, upLabel, mul_assoc]

/-- The way around a positive triangle may start at its middle vertex: the holonomy is trivial
exactly when `g₁₂ g₀₂⁻¹ g₀₁` is. -/
theorem holonomy_eq_one_iff_start_one (o : T.Orientation 2) (x : T.Simplex 1 → G)
    (f : T.Simplex 2) (hs : o.sign f = 1) :
    holonomy o (fun _ => false) x f = 1 ↔
      x (f.edge 1 2 (by decide)) * (x (f.edge 0 2 (by decide)))⁻¹ *
        x (f.edge 0 1 (by decide)) = 1 := by
  have key : ∀ a b c : G, a * b * c⁻¹ = 1 ↔ b * c⁻¹ * a = 1 := fun a b c => by
    rw [show a * b * c⁻¹ = a * (b * c⁻¹ * a) * a⁻¹ by group, conj_eq_one_iff]
  rw [holonomy_of_sign_eq_one o x f hs]
  exact key _ _ _

/-- The way around a positive triangle may start at its largest vertex: the holonomy is trivial
exactly when `g₀₂⁻¹ g₀₁ g₁₂` is. -/
theorem holonomy_eq_one_iff_start_two (o : T.Orientation 2) (x : T.Simplex 1 → G)
    (f : T.Simplex 2) (hs : o.sign f = 1) :
    holonomy o (fun _ => false) x f = 1 ↔
      (x (f.edge 0 2 (by decide)))⁻¹ * x (f.edge 0 1 (by decide)) *
        x (f.edge 1 2 (by decide)) = 1 := by
  have key : ∀ a b c : G, a * b * c⁻¹ = 1 ↔ c⁻¹ * a * b = 1 := fun a b c => by
    rw [show c⁻¹ * a * b = c⁻¹ * (a * b * c⁻¹) * c⁻¹⁻¹ by group, conj_eq_one_iff]
  rw [holonomy_of_sign_eq_one o x f hs]
  exact key _ _ _

/-- Whether the holonomy around a triangle is trivial does not depend on the orientation: the two
directions around the triangle give inverse holonomies. -/
theorem holonomy_eq_one_iff_orientation (o o' : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (x : T.Simplex 1 → G) (f : T.Simplex 2) :
    holonomy o rev x f = 1 ↔ holonomy o' rev x f = 1 := by
  rw [holonomy_eq_one_iff, holonomy_eq_one_iff]

/-- The label read upwards on an edge does not change when the edge is reversed and its label is
inverted. -/
theorem upLabel_update_rev (rev : T.Simplex 1 → Bool) (x : T.Simplex 1 → G) (e e' : T.Simplex 1) :
    upLabel (Function.update rev e (!rev e)) (Function.update x e (x e)⁻¹) e' =
      upLabel rev x e' := by
  unfold upLabel
  by_cases he : e' = e
  · subst he
    cases rev e' <;> simp
  · simp [Function.update_of_ne he]

/-- Reversing an edge and inverting its label does not change the holonomy around any
triangle. -/
theorem holonomy_update_rev (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (x : T.Simplex 1 → G) (e : T.Simplex 1) (f : T.Simplex 2) :
    holonomy o (Function.update rev e (!rev e)) (Function.update x e (x e)⁻¹) f =
      holonomy o rev x f := by
  rw [holonomy_eq, holonomy_eq]
  simp only [upHolonomy, upLabel_update_rev]

/-- Reversing an edge and inverting its label commutes with the gauge transformations: the models
for two orientations of the edges differ by the inversion of the labels of the reversed edges. -/
theorem act_update_rev (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h : G)
    (x : T.Simplex 1 → G) (e : T.Simplex 1) :
    act (Function.update rev e (!rev e)) v h (Function.update x e (x e)⁻¹) =
      Function.update (act rev v h x) e (act rev v h x e)⁻¹ := by
  funext e'
  have h01 := vertex_zero_ne_vertex_one e'
  by_cases he : e' = e
  · subst he
    rw [Function.update_self]
    unfold act tail head
    cases rev e'
    · by_cases h0 : v = e'.vertex 0
      · simp [h0, h01]
      · by_cases h1 : v = e'.vertex 1
        · simp [h1, h01.symm]
        · simp [h0, h1]
    · by_cases h0 : v = e'.vertex 0
      · simp [h0, h01]
      · by_cases h1 : v = e'.vertex 1
        · simp [h1, h01.symm]
        · simp [h0, h1]
  · rw [Function.update_of_ne he]
    unfold act tail head
    simp [Function.update_of_ne he]

end Labellings

section Operators

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type*} [Group G]
  [Fintype G] [DecidableEq G]

/-- `L_h(v)` sends the basis vector of a labelling to the basis vector of its gauge transform. -/
theorem gaugeOp_single (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h : G)
    (x : T.Simplex 1 → G) :
    gaugeOp rev v h (EuclideanSpace.single x 1) = EuclideanSpace.single (act rev v h x) 1 :=
  gaugeOp_apply_single rev v h x 1

/-- The operator of the identity of the group is the identity. -/
theorem gaugeOp_one_eq (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) :
    gaugeOp rev v (1 : G) = 1 :=
  gaugeOp_one rev v

/-- `h ↦ L_h(v)` is multiplicative: `L_{hk}(v) = L_h(v) L_k(v)`. -/
theorem gaugeOp_mul_eq (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h k : G) :
    gaugeOp rev v (h * k) = gaugeOp rev v h * gaugeOp rev v k :=
  (gaugeOp_mul rev v h k).symm

/-- The operators `L_h(v)` are unitary. -/
theorem star_gaugeOp_mul_self (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h : G) :
    star (gaugeOp rev v h) * gaugeOp rev v h = 1 := by
  rw [star_gaugeOp, gaugeOp_mul, inv_mul_cancel, gaugeOp_one]

/-- The coefficients of `A(v)` applied to a basis vector add up to `1`: the vertex term is an
average of permutations of the basis. -/
theorem sum_vertexTerm_single (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices)
    (x : T.Simplex 1 → G) :
    ∑ y, (vertexTerm rev v (EuclideanSpace.single x (1 : ℂ))).ofLp y = 1 := by
  have hc := card_ne_zero (G := G)
  have hA : vertexTerm rev v (EuclideanSpace.single x (1 : ℂ)) =
      (Fintype.card G : ℂ)⁻¹ • ∑ h : G, EuclideanSpace.single (act rev v h x) (1 : ℂ) := by
    simp only [vertexTerm, smul_apply, sum_apply,
      gaugeOp_apply_single]
  rw [hA]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [PiLp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- The vertex term is idempotent. -/
theorem vertexTerm_isIdempotentElem (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) :
    IsIdempotentElem (vertexTerm (G := G) rev v) :=
  vertexTerm_mul_self rev v

/-- The vertex term is Hermitian. -/
theorem vertexTerm_isSelfAdjoint (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) :
    IsSelfAdjoint (vertexTerm (G := G) rev v) :=
  isSelfAdjoint_vertexTerm rev v

/-- The vertex term fixes exactly the vectors fixed by all the operators `L_h(v)`: it is the
projection onto the gauge invariant vectors at `v`. -/
theorem vertexTerm_apply_eq_self_iff_gaugeOp (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices)
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → G)) :
    vertexTerm rev v ψ = ψ ↔ ∀ h : G, gaugeOp rev v h ψ = ψ := by
  constructor
  · intro hψ h
    have h1 := congrArg (fun A : EuclideanSpace ℂ (T.Simplex 1 → G) →L[ℂ]
      EuclideanSpace ℂ (T.Simplex 1 → G) => A ψ) (gaugeOp_mul_vertexTerm rev v h)
    simp only [mul_apply_eq_comp, hψ] at h1
    exact h1
  · intro hψ
    have hc := card_ne_zero (G := G)
    simp only [vertexTerm, smul_apply, sum_apply, hψ,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rw [inv_mul_cancel₀ hc, one_smul]

/-- The face term fixes the basis vector of a labelling with trivial holonomy around the
triangle. -/
theorem faceTerm_single_of_holonomy (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (f : T.Simplex 2) (x : T.Simplex 1 → G) (hx : holonomy o rev x f = 1) :
    faceTerm o rev f (EuclideanSpace.single x 1) = EuclideanSpace.single x 1 := by
  rw [faceTerm_apply_single, if_pos hx]

/-- The face term kills the basis vector of a labelling with nontrivial holonomy around the
triangle. -/
theorem faceTerm_single_of_holonomy_ne (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (f : T.Simplex 2) (x : T.Simplex 1 → G) (hx : holonomy o rev x f ≠ 1) :
    faceTerm o rev f (EuclideanSpace.single x 1) = 0 := by
  rw [faceTerm_apply_single, if_neg hx]

/-- The face term is idempotent. -/
theorem faceTerm_isIdempotentElem (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (f : T.Simplex 2) : IsIdempotentElem (faceTerm (G := G) o rev f) :=
  faceTerm_mul_self o rev f

/-- The face term is Hermitian. -/
theorem faceTerm_isSelfAdjoint (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (f : T.Simplex 2) : IsSelfAdjoint (faceTerm (G := G) o rev f) :=
  isSelfAdjoint_faceTerm o rev f

/-- The vertex terms commute with each other. -/
theorem vertexTerm_commute (rev : T.Simplex 1 → Bool) (v w : Fin T.numVertices) :
    Commute (vertexTerm (G := G) rev v) (vertexTerm rev w) :=
  commute_vertexTerm rev v w

/-- The face terms commute with each other. -/
theorem faceTerm_commute (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (f f' : T.Simplex 2) :
    Commute (faceTerm (G := G) o rev f) (faceTerm o rev f') :=
  commute_faceTerm o rev f f'

/-- Every vertex term commutes with every face term. -/
theorem vertexTerm_commute_faceTerm (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (v : Fin T.numVertices) (f : T.Simplex 2) :
    Commute (vertexTerm (G := G) rev v) (faceTerm o rev f) :=
  commute_vertexTerm_faceTerm o rev v f

end Operators

section Hamiltonian

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) (o : T.Orientation 2)
  (rev : T.Simplex 1 → Bool) (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- The Hamiltonian is Hermitian. -/
theorem hamiltonian_isSelfAdjoint : IsSelfAdjoint (quantumDoubleHamiltonian T o rev G) :=
  isSelfAdjoint_quantumDoubleHamiltonian T o rev G

/-- The ground states are the common fixed vectors of all the vertex terms and all the face
terms: the gauge invariant vectors supported on the labellings that are flat around every
triangle. -/
theorem mem_groundSpace_iff (ψ : EuclideanSpace ℂ (T.Simplex 1 → G)) :
    ψ ∈ groundSpace (quantumDoubleHamiltonian T o rev G) ↔
      (∀ v, vertexTerm rev v ψ = ψ) ∧ ∀ f, faceTerm o rev f ψ = ψ := by
  rw [← SetLike.mem_coe, coe_groundSpace_quantumDoubleHamiltonian]
  rfl

/-- The ground energy is minus the number of vertices and triangles: every term takes its
largest eigenvalue `1` on the ground states. -/
theorem groundEnergy_eq :
    groundEnergy (quantumDoubleHamiltonian T o rev G) =
      -((T.numVertices : ℝ) + Fintype.card (T.Simplex 2)) :=
  groundEnergy_quantumDoubleHamiltonian T o rev G

/-- For the trivial group the space is a line and the Hamiltonian is minus the number of vertices
and triangles. -/
theorem hamiltonian_unit :
    quantumDoubleHamiltonian T o rev Unit =
      -((T.numVertices : ℂ) + (Fintype.card (T.Simplex 2) : ℂ)) • 1 := by
  ext1 ψ
  rw [quantumDoubleHamiltonian_apply_of_fixed T o rev Unit ψ]
  · simp
  · intro v
    rw [vertexTerm_apply_eq_self_iff]
    intro h y
    rw [Subsingleton.elim (act rev v h y) y]
  · intro f
    rw [faceTerm_apply_eq_self_iff]
    intro x hx
    exact absurd (Subsingleton.elim _ _) hx

/-- No basis vector is a ground state when the group is not trivial and there is an edge: the
ground states are invariant under the gauge transformations, which move every labelling. -/
theorem single_notMem_groundSpace [Nontrivial G] (e : T.Simplex 1) (x : T.Simplex 1 → G) :
    EuclideanSpace.single x (1 : ℂ) ∉ groundSpace (quantumDoubleHamiltonian T o rev G) := by
  rw [mem_groundSpace_iff]
  rintro ⟨hv, -⟩
  obtain ⟨h, hh⟩ := exists_ne (1 : G)
  have h1 := (vertexTerm_apply_eq_self_iff rev (e.vertex 0) _).mp (hv (e.vertex 0)) h x
  have hne : act rev (e.vertex 0) h x ≠ x := by
    intro hx
    have he := congrFun hx e
    cases hr : rev e
    · rw [act_apply_vertex_zero rev e h x hr] at he
      exact hh (mul_eq_right.mp he)
    · rw [act_apply_vertex_zero_of_rev rev e h x hr] at he
      exact hh (inv_eq_one.mp (mul_eq_left.mp he))
  simp [hne] at h1

omit [Fintype G] [DecidableEq G] in
/-- With all edges running upwards, the labellings with trivial holonomy around every triangle
are the flat colourings of the Dijkgraaf–Witten state sum, those with `g₀₁ g₁₂ = g₀₂` on every
triangle. -/
theorem forall_holonomy_eq_one_iff_flatColouring (x : T.Simplex 1 → G) :
    (∀ f, holonomy o (fun _ => false) x f = 1) ↔
      ∃ g : T.FlatColouring G, (g : T.Simplex 1 → G) = x := by
  have key : ∀ f : T.Simplex 2, holonomy o (fun _ => false) x f = 1 ↔
      x (f.edge 0 1 (by decide)) * x (f.edge 1 2 (by decide)) = x (f.edge 0 2 (by decide)) := by
    intro f
    rw [holonomy_eq_one_iff]
    simp [upHolonomy, upLabel, mul_inv_eq_one]
  constructor
  · intro h
    exact ⟨⟨x, fun s => (key s).mp (h s)⟩, rfl⟩
  · rintro ⟨g, rfl⟩ f
    exact (key f).mpr (g.2 f)

omit [Group G] [Fintype G] [DecidableEq G] in
/-- For the group of order two the model is the toric code in its form with projections: read on
bit strings, the Hamiltonian has the matrix entries of `-∑_v (1 + A_v) / 2 - ∑_f (1 + B_f) / 2`,
where `A_v` is the product of the Pauli operators `σˣ` on the edges at the vertex `v` and `B_f`
the product of the operators `σᶻ` on the three edges of the triangle `f`.  A labelling by the
group of order two, written multiplicatively, is read as the bit string of its exponents. -/
theorem hamiltonian_zmod_two (x y : T.Simplex 1 → ZMod 2) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (quantumDoubleHamiltonian T o rev (Multiplicative (ZMod 2)))
        (fun e => Multiplicative.ofAdd (x e)) (fun e => Multiplicative.ofAdd (y e)) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (-(∑ v : Fin T.numVertices, (1 / 2 : ℂ) •
            (1 + pauliXString fun e : T.Simplex 1 => if v ∈ e.1 then 1 else 0)) -
          ∑ f : T.Simplex 2, (1 / 2 : ℂ) •
            (1 + pauliZString fun e : T.Simplex 1 => if e.1 ⊆ f.1 then 1 else 0)) x y := by
  simp only [quantumDoubleHamiltonian, map_sub, map_neg, map_sum, Matrix.sub_apply,
    Matrix.neg_apply, Matrix.sum_apply, toEuclideanCLM_symm_vertexTerm_ofAdd,
    toEuclideanCLM_symm_faceTerm_ofAdd]

omit [Group G] [Fintype G] [DecidableEq G] in
/-- For the group of order two the model is the quantum-double Hamiltonian of the toric code on
the edges and the triangles of the triangulation: the unitary map that reads a labelling by the
group of order two as the bit string of its exponents carries the one Hamiltonian to the
other. -/
theorem bitsIsometry_hamiltonian_zmod_two
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → Multiplicative (ZMod 2))) :
    QuantumDouble.bitsIsometry T (quantumDoubleHamiltonian T o rev (Multiplicative (ZMod 2)) ψ) =
      HamiltonianSchema.toricCode.doubleHamiltonian T.complex (QuantumDouble.bitsIsometry T ψ) :=
  QuantumDouble.bitsIsometry_quantumDoubleHamiltonian T o rev ψ

omit [Group G] [DecidableEq G] in
/-- The space of the model has dimension `|G| ^ E` for `E` edges: one tensor factor of dimension
`|G|` for each edge. -/
theorem finrank_register :
    Module.finrank ℂ (EuclideanSpace ℂ (T.Simplex 1 → G)) =
      Fintype.card G ^ Fintype.card (T.Simplex 1) := by
  rw [finrank_euclideanSpace, Fintype.card_fun]

end Hamiltonian

section Reversal

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type*} [Group G]

/-- Inverting the label of the edge `e`, an involution of the labellings. -/
def invertAt (e : T.Simplex 1) : Equiv.Perm (T.Simplex 1 → G) :=
  Function.Involutive.toPerm (fun x => Function.update x e (x e)⁻¹) fun x => by simp

variable [Fintype G] [DecidableEq G]

/-- The models for two orientations of an edge are unitarily equivalent: the unitary map that
permutes the basis vectors by inverting the label of the edge `e` carries the Hamiltonian for an
orientation of the edges to the Hamiltonian for the orientation with `e` reversed. -/
theorem hamiltonian_update_rev (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (e : T.Simplex 1)
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → G)) :
    quantumDoubleHamiltonian T o (Function.update rev e (!rev e)) G
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (invertAt e) ψ) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (invertAt e)
        (quantumDoubleHamiltonian T o rev G ψ) := by
  have hW : ∀ (φ : EuclideanSpace ℂ (T.Simplex 1 → G)) (y : T.Simplex 1 → G),
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (invertAt e) φ).ofLp y =
        φ.ofLp (Function.update y e (y e)⁻¹) := fun φ y => rfl
  have hinv : ∀ y : T.Simplex 1 → G,
      Function.update (Function.update y e (y e)⁻¹) e (Function.update y e (y e)⁻¹ e)⁻¹ = y :=
    fun y => by simp
  have hact : ∀ (v : Fin T.numVertices) (h : G) (y : T.Simplex 1 → G),
      Function.update (act (Function.update rev e (!rev e)) v h y) e
          (act (Function.update rev e (!rev e)) v h y e)⁻¹ =
        act rev v h (Function.update y e (y e)⁻¹) := by
    intro v h y
    have h1 := act_update_rev rev v h (Function.update y e (y e)⁻¹) e
    rw [hinv] at h1
    rw [h1, hinv]
  have hhol : ∀ (f : T.Simplex 2) (y : T.Simplex 1 → G),
      holonomy o (Function.update rev e (!rev e)) y f =
        holonomy o rev (Function.update y e (y e)⁻¹) f := by
    intro f y
    have h1 := holonomy_update_rev o rev (Function.update y e (y e)⁻¹) e f
    rwa [hinv] at h1
  have hV : ∀ v, vertexTerm (Function.update rev e (!rev e)) v
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (invertAt e) ψ) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (invertAt e) (vertexTerm rev v ψ) := by
    intro v
    ext y
    rw [vertexTerm_apply, hW, vertexTerm_apply]
    simp only [hW, hact]
  have hF : ∀ f, faceTerm o (Function.update rev e (!rev e)) f
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (invertAt e) ψ) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (invertAt e) (faceTerm o rev f ψ) := by
    intro f
    ext y
    rw [faceTerm_apply, hW, hW, faceTerm_apply, hhol]
  unfold quantumDoubleHamiltonian
  simp only [sub_apply, neg_apply, sum_apply, hV, hF, map_sub, map_neg, map_sum]

end Reversal

section Locality

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type*} [Group G]
  [Fintype G] [DecidableEq G]

/-- The vertex term acts only on the edges at the vertex: it is `A ⊗ Id` for an operator `A` on
the tensor factors of the edges that contain the vertex. -/
theorem exists_vertexTerm_eq_localOpOn (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) :
    ∃ A, vertexTerm (G := G) rev v =
      localOpOn (L := fun _ : T.Simplex 1 => G)
        (Finset.univ.filter fun e : T.Simplex 1 => v ∈ e.1) A := by
  have hM : vertexTerm (G := G) rev v = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.of fun y x : T.Simplex 1 → G =>
        (Fintype.card G : ℂ)⁻¹ * ∑ h : G, if y = act rev v h x then 1 else 0) := by
    rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply (vertexTerm rev v)]
    congr 1
    ext y x
    rw [toEuclideanCLM_symm_vertexTerm, Matrix.of_apply]
  rw [hM]
  have hS : ∀ i : T.Simplex 1, i ∉ Finset.univ.filter (fun e : T.Simplex 1 => v ∈ e.1) ↔
      v ∉ i.1 := fun i => by simp
  refine exists_toEuclideanCLM_eq_localOpOn (L := fun _ : T.Simplex 1 => G) _ (fun _ => 1) _
    (fun y x hyx => ?_)
    (fun y x y' x' hy hx hyx hyx' => ?_)
  · rw [Matrix.of_apply]
    push Not at hyx
    obtain ⟨i, hi, hne⟩ := hyx
    have : ∀ h : G, y ≠ act rev v h x := fun h hy =>
      hne ((congrFun hy i).trans (act_apply_of_notMem rev i v h x ((hS i).mp hi)))
    simp [this]
  · rw [Matrix.of_apply, Matrix.of_apply]
    have key : ∀ h : G, y = act rev v h x ↔ y' = act rev v h x' := by
      intro h
      have hcongr : ∀ i : T.Simplex 1, v ∈ i.1 → act rev v h x i = act rev v h x' i := by
        intro i hi
        have hxi : x i = x' i := hx i (by simpa using hi)
        simp only [act, hxi]
      constructor
      · intro hy'
        funext i
        by_cases hi : v ∈ i.1
        · rw [← hy i (by simpa using hi), congrFun hy' i, hcongr i hi]
        · rw [hyx' i ((hS i).mpr hi), act_apply_of_notMem rev i v h x' hi]
      · intro hy'
        funext i
        by_cases hi : v ∈ i.1
        · rw [hy i (by simpa using hi), congrFun hy' i, hcongr i hi]
        · rw [hyx i ((hS i).mpr hi), act_apply_of_notMem rev i v h x hi]
    simp only [key]

/-- The face term acts only on the three edges of the triangle: it is `B ⊗ Id` for an operator
`B` on the tensor factors of these edges. -/
theorem exists_faceTerm_eq_localOpOn (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (f : T.Simplex 2) :
    ∃ B, faceTerm (G := G) o rev f =
      localOpOn (L := fun _ : T.Simplex 1 => G)
        {f.edge 0 1 (by decide), f.edge 1 2 (by decide), f.edge 0 2 (by decide)} B := by
  unfold faceTerm
  refine exists_toEuclideanCLM_eq_localOpOn (L := fun _ : T.Simplex 1 => G) _ (fun _ => 1) _
    (fun y x hyx => ?_) (fun y x y' x' hy hx hyx hyx' => ?_)
  · rw [Matrix.diagonal_apply_ne]
    rintro rfl
    exact hyx fun _ _ => rfl
  · have h01 := hx (f.edge 0 1 (by decide)) (by simp)
    have h12 := hx (f.edge 1 2 (by decide)) (by simp)
    have h02 := hx (f.edge 0 2 (by decide)) (by simp)
    have hhol : holonomy o rev x f = holonomy o rev x' f := by
      simp only [holonomy, transport, h01, h12, h02]
    have hiff : y = x ↔ y' = x' := by
      constructor
      · intro h
        funext i
        by_cases hi : i ∈ ({f.edge 0 1 (by decide), f.edge 1 2 (by decide),
            f.edge 0 2 (by decide)} : Finset (T.Simplex 1))
        · rw [← hy i hi, congrFun h i, hx i hi]
        · exact hyx' i hi
      · intro h
        funext i
        by_cases hi : i ∈ ({f.edge 0 1 (by decide), f.edge 1 2 (by decide),
            f.edge 0 2 (by decide)} : Finset (T.Simplex 1))
        · rw [hy i hi, congrFun h i, ← hx i hi]
        · exact hyx i hi
    by_cases hyx0 : y = x
    · have hyx1 := hiff.mp hyx0
      subst hyx0
      subst hyx1
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hhol]
    · rw [Matrix.diagonal_apply_ne _ hyx0, Matrix.diagonal_apply_ne _ (fun h => hyx0 (hiff.mpr h))]

end Locality

section Sphere

open TriangulationB

/-- The boundary of the tetrahedron has four triangles. -/
theorem card_simplex_two_tetrahedron : Fintype.card ((simplexBoundaryB 2).Simplex 2) = 4 := by
  rw [← Fintype.card_congr (simplexBoundaryB.facetEquiv 2), Fintype.card_fin]

/-- On the boundary of the tetrahedron, a sphere with four vertices and four triangles, the
ground energy is `-8`, for every finite group and every orientation of the edges. -/
theorem groundEnergy_tetrahedron (rev : (simplexBoundaryB 2).Simplex 1 → Bool) (G : Type*)
    [Group G] [Fintype G] [DecidableEq G] :
    groundEnergy (quantumDoubleHamiltonian (simplexBoundaryB 2) (simplexBoundaryB.orientation 2)
      rev G) = -8 := by
  rw [groundEnergy_quantumDoubleHamiltonian, card_simplex_two_tetrahedron]
  change -(((4 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) = -8
  norm_num

/-- On the boundary of the tetrahedron the ground space is the line spanned by the sum of the
basis vectors of the labellings with trivial holonomy around the four triangles: every such
labelling is a gauge transform of the labelling by the identity. -/
theorem groundSpace_tetrahedron (rev : (simplexBoundaryB 2).Simplex 1 → Bool) (G : Type*)
    [Group G] [Fintype G] [DecidableEq G] :
    groundSpace (quantumDoubleHamiltonian (simplexBoundaryB 2) (simplexBoundaryB.orientation 2)
      rev G) = Submodule.span ℂ {flatState (simplexBoundaryB.orientation 2) rev G} := by
  apply le_antisymm
  · intro ψ hψ
    rw [mem_groundSpace_iff] at hψ
    obtain ⟨hv, hf⟩ := hψ
    have hinv := fun v => (vertexTerm_apply_eq_self_iff rev v ψ).mp (hv v)
    have hzero := fun f =>
      (faceTerm_apply_eq_self_iff (simplexBoundaryB.orientation 2) rev f ψ).mp (hf f)
    rw [Submodule.mem_span_singleton]
    refine ⟨ψ.ofLp 1, ?_⟩
    ext x
    simp only [flatState, PiLp.smul_apply, smul_eq_mul]
    by_cases hx : ∀ f, holonomy (simplexBoundaryB.orientation 2) rev x f = 1
    · rw [if_pos hx, mul_one]
      exact (apply_eq_apply_one_of_holonomy rev (fun y => ψ.ofLp y)
        (fun v h y => hinv v h y) x hx).symm
    · rw [if_neg hx, mul_zero]
      push Not at hx
      obtain ⟨f, hf'⟩ := hx
      exact (hzero f x hf').symm
  · rw [Submodule.span_singleton_le_iff_mem, mem_groundSpace_iff]
    exact ⟨vertexTerm_flatState _ rev, faceTerm_flatState _ rev⟩

/-- On the boundary of the tetrahedron, a sphere, the ground state is unique, for every finite
group and every orientation of the edges. -/
theorem finrank_groundSpace_tetrahedron (rev : (simplexBoundaryB 2).Simplex 1 → Bool)
    (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Module.finrank ℂ (groundSpace (quantumDoubleHamiltonian (simplexBoundaryB 2)
      (simplexBoundaryB.orientation 2) rev G)) = 1 := by
  rw [groundSpace_tetrahedron, finrank_span_singleton (flatState_ne_zero _ rev)]

end Sphere

section Coefficients

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) (o : T.Orientation 2)
  (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- The coefficients of the Hamiltonian applied to the basis vector of a labelling `x` add up to
minus the number of the vertices and of the triangles on which `x` is flat, `g₀₁ g₁₂ = g₀₂`,
all the edges running upwards: each vertex term is an average of basis vectors, and a face term
keeps the basis vector or kills it. -/
theorem sum_hamiltonian_single (x : T.Simplex 1 → G) :
    ∑ y, (quantumDoubleHamiltonian T o (fun _ => false) G
        (EuclideanSpace.single x (1 : ℂ))).ofLp y =
      -((T.numVertices : ℂ) + ((Finset.univ.filter fun f : T.Simplex 2 =>
        x (f.edge 0 1 (by decide)) * x (f.edge 1 2 (by decide)) =
          x (f.edge 0 2 (by decide))).card : ℂ)) := by
  have key : ∀ f : T.Simplex 2, holonomy o (fun _ => false) x f = 1 ↔
      x (f.edge 0 1 (by decide)) * x (f.edge 1 2 (by decide)) = x (f.edge 0 2 (by decide)) := by
    intro f
    rw [holonomy_eq_one_iff]
    simp [upHolonomy, upLabel, mul_inv_eq_one]
  have hB : ∀ f : T.Simplex 2,
      ∑ y, (faceTerm o (fun _ => false) f (EuclideanSpace.single x (1 : ℂ))).ofLp y =
        if x (f.edge 0 1 (by decide)) * x (f.edge 1 2 (by decide)) =
          x (f.edge 0 2 (by decide)) then 1 else 0 := by
    intro f
    rw [faceTerm_apply_single]
    by_cases h : holonomy o (fun _ => false) x f = 1
    · rw [if_pos h, if_pos ((key f).1 h)]
      simp [PiLp.single_apply]
    · rw [if_neg h, if_neg fun h' => h ((key f).2 h')]
      simp
  simp only [quantumDoubleHamiltonian, sub_apply, neg_apply, sum_apply, WithLp.ofLp_sub,
    WithLp.ofLp_neg, WithLp.ofLp_sum, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hF : ∑ y, ∑ f : T.Simplex 2,
      (faceTerm o (fun _ => false) f (EuclideanSpace.single x (1 : ℂ))).ofLp y =
      ∑ f : T.Simplex 2, ∑ y,
        (faceTerm o (fun _ => false) f (EuclideanSpace.single x (1 : ℂ))).ofLp y :=
    Finset.sum_comm
  have hV : ∑ y, ∑ v : Fin T.numVertices,
      (vertexTerm (fun _ => false) v (EuclideanSpace.single x (1 : ℂ))).ofLp y =
      ∑ v : Fin T.numVertices, ∑ y,
        (vertexTerm (fun _ => false) v (EuclideanSpace.single x (1 : ℂ))).ofLp y :=
    Finset.sum_comm
  rw [hF, hV]
  simp only [sum_vertexTerm_single, hB, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_boole, nsmul_eq_mul, mul_one]
  ring

/-- The Hamiltonian does not connect a labelling that is flat on a triangle, `g₀₁ g₁₂ = g₀₂`,
to one that is not, all the edges running upwards: the gauge transformations, which multiply by
`h` on the left where an edge starts and by `h⁻¹` on the right where it ends, keep a labelling
flat, and the face terms are diagonal. -/
theorem hamiltonian_single_apply_eq_zero (x y : T.Simplex 1 → G) (f : T.Simplex 2)
    (hx : x (f.edge 0 1 (by decide)) * x (f.edge 1 2 (by decide)) = x (f.edge 0 2 (by decide)))
    (hy : y (f.edge 0 1 (by decide)) * y (f.edge 1 2 (by decide)) ≠
      y (f.edge 0 2 (by decide))) :
    (quantumDoubleHamiltonian T o (fun _ => false) G
      (EuclideanSpace.single x (1 : ℂ))).ofLp y = 0 := by
  have key : ∀ z : T.Simplex 1 → G, holonomy o (fun _ => false) z f = 1 ↔
      z (f.edge 0 1 (by decide)) * z (f.edge 1 2 (by decide)) = z (f.edge 0 2 (by decide)) := by
    intro z
    rw [holonomy_eq_one_iff]
    simp [upHolonomy, upLabel, mul_inv_eq_one]
  have hxy : y ≠ x := by
    rintro rfl
    exact hy hx
  have hA : ∀ v, (vertexTerm (fun _ => false) v (EuclideanSpace.single x (1 : ℂ))).ofLp y =
      0 := by
    intro v
    rw [vertexTerm_apply]
    have h0 : ∀ h : G,
        (EuclideanSpace.single x (1 : ℂ)).ofLp (act (fun _ => false) v h y) = 0 := by
      intro h
      rw [PiLp.single_apply, if_neg]
      intro hact
      apply hy
      rw [← key y, ← holonomy_act_eq_one_iff o (fun _ => false) v h y f, hact, key x]
      exact hx
    rw [Finset.sum_eq_zero fun h _ => h0 h, mul_zero]
  have hB : ∀ f', (faceTerm o (fun _ => false) f' (EuclideanSpace.single x (1 : ℂ))).ofLp y =
      0 := by
    intro f'
    rw [faceTerm_apply, PiLp.single_apply, if_neg hxy, mul_zero]
  simp [quantumDoubleHamiltonian, hA, hB]

end Coefficients

end QuantumDoubleTest

end Quantum
