/-
Tests for the vertices of the lifted triangulation.
-/
import Canon.Lemmas.Ptolemy.CubeDecoration
import Canon.Lemmas.Ptolemy.VertexStabilizer
import Canon.Lemmas.Supplements.VertexCosets.CircleTimesSphere
import Canon.Lemmas.Supplements.VertexCosets.Normalizer
import Canon.Lemmas.Supplements.VertexCosets.TorusCusp

/-!
# Tests for `Ptolemy.LiftedVertex` and `Ptolemy.DecoratedRepresentation.vertexCoset`

* The covering map takes the vertices of the lifted triangulation onto those of the gluing, and two
  of them lie over the same vertex if and only if a loop takes one to the other.
* The source's definition of a decoration: every equivariant assignment of cosets of `N` to the
  vertices is that of one decorated representation, and all are so. If a loop fixes a vertex with
  the coset `a N`, its value lies in `a N a⁻¹`.
* A decoration is determined by the cosets at one lift of each vertex, which are arbitrary but for
  the last condition. Conjugation of the representation by `a` multiplies the cosets by `a`.
* In an ideal triangulation of a compact manifold with boundary the stabilisers of the vertices are
  the peripheral subgroups.
* On eight tetrahedra glued as a cube a loop moves every vertex. A decoration has the cosets of the
  matrices with rows `(1, 0)`, `(i, 1)` at the vertices `i` of a lifted tetrahedron, and of their
  negatives at the images under a loop.
-/

namespace Ptolemy.LiftedVertexSanity

open Matrix Set
open scoped Manifold

universe u v

variable {Y : Type u} [TopologicalSpace Y] {τ : Type v} {g : TetrahedralGluing τ}
  {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y} {n : ℕ}

/-- If two vertices of tetrahedra are identified in the gluing, then each lift of the first is a
lift of the second. -/
theorem exists_lift_eq_of_vertex_eq {t t' : τ} {i i' : Fin 4} (h : g.vertex t i = g.vertex t' i')
    (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre t))) :
    ∃ ξ' : Path.Homotopic.Quotient y₀ (ι (g.centre t')),
      LiftedVertex.mk t ξ i = LiftedVertex.mk t' ξ' i' := by
  let R : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → (Σ _ : τ, stdSimplex ℝ (Fin 4)) → Prop := fun x y =>
    ∀ i, (x.2 : Fin 4 → ℝ) i = 1 → ∃ i', (y.2 : Fin 4 → ℝ) i' = 1 ∧
      ∀ ξ : Path.Homotopic.Quotient y₀ (ι (g.centre x.1)), ∃ ξ',
        (Quot.mk _ ⟨x.1, ξ, i⟩ : LiftedVertex g ι y₀) = Quot.mk _ ⟨y.1, ξ', i'⟩
  have key : ∀ x y, Relation.EqvGen g.Glued x y → R x y ∧ R y x := fun x y hxy => by
    induction hxy with
    | refl x =>
      exact ⟨fun i hi => ⟨i, hi, fun ξ => ⟨ξ, rfl⟩⟩, fun i hi => ⟨i, hi, fun ξ => ⟨ξ, rfl⟩⟩⟩
    | symm x y _ h => exact h.symm
    | trans x y z _ _ h h' =>
      have tr : ∀ {x y z}, R x y → R y z → R x z := fun h h' i hi => by
        obtain ⟨j, hj, hξ⟩ := h i hi
        obtain ⟨k, hk, hξ'⟩ := h' j hj
        refine ⟨k, hk, fun ξ => ?_⟩
        obtain ⟨ξ', e⟩ := hξ ξ
        obtain ⟨ξ'', e'⟩ := hξ' ξ'
        exact ⟨ξ'', e.trans e'⟩
      exact ⟨tr h.1 h'.1, tr h'.2 h.2⟩
    | rel x y h =>
      obtain ⟨t, x⟩ := x
      obtain ⟨t', y⟩ := y
      obtain ⟨a, ha, rfl, hc⟩ := h
      have step : ∀ i, (x : Fin 4 → ℝ) i = 1 → ∀ ξ : Path.Homotopic.Quotient y₀ (ι (g.centre t)),
          (Quot.mk _ ⟨t, ξ, i⟩ : LiftedVertex g ι y₀) = Quot.mk _ ⟨(g.partner (t, a)).1,
            ξ.trans (.mk ((g.crossing (t, a)).map ι.continuous)), g.vertexMap (t, a) i⟩ :=
        fun i hi ξ => Quot.sound ⟨a, fun e : i = a => one_ne_zero (hi.symm.trans (e ▸ ha)), rfl⟩
      refine ⟨fun i hi => ⟨g.vertexMap (t, a) i, (hc i).trans hi, fun ξ => ⟨_, step i hi ξ⟩⟩,
        fun i hi => ?_⟩
      obtain ⟨i, rfl⟩ := (g.vertexMap (t, a)).surjective i
      have hi' := (hc i).symm.trans hi
      refine ⟨i, hi', fun ξ => ⟨ξ.trans (.symm (.mk ((g.crossing (t, a)).map ι.continuous))), ?_⟩⟩
      refine .trans ?_ (step i hi' _).symm
      exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext (by
        simp [Path.Homotopic.Quotient.trans_assoc]) rfl)))
  obtain ⟨j, hj, hξ⟩ := (key _ _ (Quot.eqvGen_exact h)).1 i
    (Pi.single_eq_same (M := fun _ => ℝ) i 1)
  have : j = i' := by
    by_contra hne
    exact zero_ne_one ((Pi.single_eq_of_ne (M := fun _ => ℝ) hne 1).symm.trans hj)
  exact this ▸ hξ ξ

/-- The vertices over `g`. -/
theorem exists_covering [PathConnectedSpace Y] :
    ∃ f : LiftedVertex g ι y₀ → g.space, range f = g.idealVertices ∧
      (∀ t ξ i, f (.mk t ξ i) = g.vertex t i) ∧
      ∀ v w, f v = f w ↔ ∃ p : FundamentalGroup Y y₀, p • v = w := by
  have hf : ∀ x y : Σ t : τ, Path.Homotopic.Quotient y₀ (ι (g.centre t)) × Fin 4,
      (∃ j, x.2.2 ≠ j ∧ y = ⟨(g.partner (x.1, j)).1,
        x.2.1.trans (.mk ((g.crossing (x.1, j)).map ι.continuous)), g.vertexMap (x.1, j) x.2.2⟩) →
      g.vertex x.1 x.2.2 = g.vertex y.1 y.2.2 := by
    rintro ⟨t, ξ, i⟩ _ ⟨j, hj, rfl⟩
    exact Quot.sound ⟨j, Pi.single_eq_of_ne' hj 1, rfl, fun c => by
      simp [Pi.single_apply, (g.vertexMap (t, j)).injective.eq_iff]⟩
  refine ⟨Quot.lift (fun x => g.vertex x.1 x.2.2) hf, ?_, fun _ _ _ => rfl, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, ξ, i⟩, rfl⟩
      exact ⟨(t, i), rfl⟩
    · rintro _ ⟨⟨t, i⟩, rfl⟩
      exact ⟨Quot.mk _ ⟨t, .mk (PathConnectedSpace.somePath _ _), i⟩, rfl⟩
  · rintro ⟨t, ξ, i⟩ ⟨t', ξ', i'⟩
    constructor
    · intro h
      obtain ⟨ξ'', e⟩ := exists_lift_eq_of_vertex_eq (y₀ := y₀) h ξ
      refine ⟨(FundamentalGroup.fromPath (ξ'.trans ξ''.symm))⁻¹, (congrArg _ e).trans ?_⟩
      refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl)))
      change (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (ξ'.trans ξ''.symm))⁻¹⁻¹).trans ξ'' = ξ'
      rw [inv_inv]
      exact (Path.Homotopic.Quotient.trans_assoc _ _ _).trans (by simp)
    · rintro ⟨p, hp⟩
      exact congrArg (Quot.lift (fun x => g.vertex x.1 x.2.2) hf) hp

/-- The decoration is equivariant. -/
theorem vertexCoset_smul (d : DecoratedRepresentation g ι y₀ n) (p : FundamentalGroup Y y₀)
    (v : LiftedVertex g ι y₀) : d.vertexCoset (p • v) = d.rep p • d.vertexCoset v := by
  obtain ⟨t, ξ, i⟩ := v
  exact d.coset_equivariant p t ξ i

/-- A decoration is an equivariant assignment of cosets of `N` to the vertices. -/
theorem existsUnique_decoratedRepresentation
    (ρ : FundamentalGroup Y y₀ →* SpecialLinearGroup (Fin n) ℂ)
    (D : LiftedVertex g ι y₀ → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    (∃! d : DecoratedRepresentation g ι y₀ n, d.rep = ρ ∧ d.vertexCoset = D) ↔
      ∀ p v, D (p • v) = ρ p • D v := by
  constructor
  · rintro ⟨d, ⟨rfl, rfl⟩, -⟩
    exact vertexCoset_smul d
  · intro hD
    refine ⟨{
      rep := ρ
      coset := fun t ξ i => D (Quot.mk _ ⟨t, ξ, i⟩)
      coset_crossing := fun f ξ i hi => congrArg D (Quot.sound ⟨f.2, hi, rfl⟩).symm
      coset_equivariant := fun p t ξ i => hD p (Quot.mk _ ⟨t, ξ, i⟩) }, ⟨rfl, ?_⟩, ?_⟩
    · funext v
      obtain ⟨t, ξ, i⟩ := v
      rfl
    · rintro ⟨ρ', c, h, h'⟩ ⟨rfl, rfl⟩
      rfl

/-- The value of a loop that fixes a vertex with the coset `a N` lies in `a N a⁻¹`. -/
theorem conj_mem_unipotentSubgroup (d : DecoratedRepresentation g ι y₀ n)
    (v : LiftedVertex g ι y₀) (a : SpecialLinearGroup (Fin n) ℂ) (ha : d.vertexCoset v = a)
    (p : FundamentalGroup Y y₀) (hp : p • v = v) :
    a⁻¹ * d.rep p * a ∈ unipotentSubgroup n := by
  have h := vertexCoset_smul d p v
  rw [hp, ha] at h
  rw [mul_assoc]
  exact QuotientGroup.eq.1 h

/-- Let `S` contain one lift of each vertex. The cosets there determine a decoration of `ρ`, and
they are arbitrary but for the condition on the loops that fix these lifts. -/
theorem existsUnique_of_lifts (ρ : FundamentalGroup Y y₀ →* SpecialLinearGroup (Fin n) ℂ)
    (S : Set (LiftedVertex g ι y₀))
    (hS : ∀ v, ∃! w, w ∈ S ∧ ∃ p : FundamentalGroup Y y₀, p • w = v)
    (D : LiftedVertex g ι y₀ → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    (∃! d : DecoratedRepresentation g ι y₀ n, d.rep = ρ ∧ ∀ w ∈ S, d.vertexCoset w = D w) ↔
      ∀ w ∈ S, ∀ p : FundamentalGroup Y y₀, p • w = w → ρ p • D w = D w := by
  constructor
  · rintro ⟨d, ⟨rfl, hd⟩, -⟩ w hw p hp
    rw [← hd w hw, ← vertexCoset_smul, hp]
  · intro hD
    choose f hf hu using hS
    choose hfS p hp using hf
    have key : ∀ q w, w ∈ S → ρ (p (q • w)) • D (f (q • w)) = ρ q • D w := fun q w hw => by
      have e : w = f (q • w) := hu (q • w) w ⟨hw, q, rfl⟩
      rw [← e, ← inv_smul_eq_iff, ← mul_smul, ← map_inv, ← map_mul]
      refine hD w hw _ ?_
      rw [mul_smul, inv_smul_eq_iff]
      exact (congrArg (p (q • w) • ·) e).trans (hp _)
    obtain ⟨d, ⟨rfl, hd⟩, -⟩ := (existsUnique_decoratedRepresentation (g := g) (ι := ι) ρ
      fun v => ρ (p v) • D (f v)).2 fun q v => by
        rw [← mul_smul, ← map_mul, ← key _ _ (hfS v), mul_smul, hp]
    refine ⟨d, ⟨rfl, fun w hw => ?_⟩, fun d' h => ?_⟩
    · have := key 1 w hw
      rw [one_smul, map_one, one_smul] at this
      exact (congrFun hd w).trans this
    · refine ((existsUnique_decoratedRepresentation _ d.vertexCoset).2
        (vertexCoset_smul d)).unique ⟨h.1, funext fun v => ?_⟩ ⟨rfl, rfl⟩
      refine .trans ?_ (congrFun hd v).symm
      rw [← h.2 _ (hfS v), ← h.1, ← vertexCoset_smul, hp]

/-- If `ρ` is decorated by the cosets `D v`, then `a ρ a⁻¹` is decorated by the cosets `a D v`. -/
theorem existsUnique_conj (d : DecoratedRepresentation g ι y₀ n)
    (a : SpecialLinearGroup (Fin n) ℂ) :
    ∃! d' : DecoratedRepresentation g ι y₀ n, d'.rep = (MulAut.conj a).toMonoidHom.comp d.rep ∧
      d'.vertexCoset = fun v => a • d.vertexCoset v :=
  (existsUnique_decoratedRepresentation _ _).2 fun p v => by
    simp [vertexCoset_smul, ← mul_smul, mul_assoc]

/-- In an ideal triangulation the stabilisers of the vertices are the peripheral subgroups. -/
theorem stabilizer_eq_peripheralSubgroup {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (h : g.space ≃ₜ BoundaryCollapse M)
    (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M) (x₀ : M) :
    (∀ v : LiftedVertex g (g.toManifold h hv) x₀,
      ∃ (a : (𝓡∂ 3).boundary M) (γ : Path (a : M) x₀),
        MulAction.stabilizer (FundamentalGroup M x₀) v =
          FundamentalGroup.peripheralSubgroupB ((𝓡∂ 3).boundary M) a γ) ∧
    ∀ (a : (𝓡∂ 3).boundary M) (γ : Path (a : M) x₀),
      ∃ v : LiftedVertex g (g.toManifold h hv) x₀,
        MulAction.stabilizer (FundamentalGroup M x₀) v =
          FundamentalGroup.peripheralSubgroupB ((𝓡∂ 3).boundary M) a γ := by
  refine ⟨?_, LiftedVertex.exists_stabilizer_eq (h := h) (hcone := hv.ge)⟩
  rintro ⟨t, ξ, i⟩
  exact LiftedVertex.exists_stabilizer_mk_eq (hcone := hv.ge)
    (hv.le (mem_image_of_mem h ⟨(t, i), rfl⟩)) ξ

/-- On eight tetrahedra glued as a cube a loop moves every vertex. -/
theorem exists_smul_ne :
    ∃ p : FundamentalGroup _ CubeDecoration.base, ∀ v : LiftedVertex CubeDecoration.gluing
      (ContinuousMap.id ↥(CubeDecoration.gluing.idealVerticesᶜ)) CubeDecoration.base,
        p • v ≠ v := by
  obtain ⟨d, -, -, ⟨p, -, hmove⟩, -⟩ := CubeDecoration.exists_decoration
  refine ⟨p, fun v hv => ?_⟩
  have h := congrArg d.vertexCoset hv
  obtain ⟨t, ξ, i⟩ := v
  exact hmove t ξ i h

/-- A decoration on these eight tetrahedra with the coset of `a`, the matrix with rows `(1, 0)`
and `(i, 1)`, at the vertex `i` of a lifted tetrahedron. A loop with the value `-1` takes the vertex
to one with the coset of `-a`, which is different. -/
theorem exists_vertexCoset_eq :
    ∃ (d : DecoratedRepresentation CubeDecoration.gluing
        (ContinuousMap.id ↥(CubeDecoration.gluing.idealVerticesᶜ)) CubeDecoration.base 2)
      (p : FundamentalGroup _ CubeDecoration.base), d.rep p = -1 ∧
      ∀ (i : Fin 4) (a : SpecialLinearGroup (Fin 2) ℂ), a.1 = !![1, 0; ((i : ℕ) : ℂ), 1] →
        d.vertexCoset (.mk (false, false, false) (.refl _) i) = a ∧
        d.vertexCoset (p • .mk (false, false, false) (.refl _) i) =
          (-a : SpecialLinearGroup (Fin 2) ℂ) ∧
        (a : SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) ≠
          (-a : SpecialLinearGroup (Fin 2) ℂ) := by
  obtain ⟨b, hb⟩ := CubeDecoration.exists_smul_frame (false, false, false) (.refl _)
  obtain ⟨p, hp⟩ := CubeDecoration.exists_rep_eq
  obtain ⟨d, ⟨hd, hd'⟩, -⟩ := existsUnique_conj CubeDecoration.cubeDecoration b⁻¹
  have hneg : CubeDecoration.signMatrix true = -1 := Subtype.ext (by
    simp [CubeDecoration.signMatrix, CubeDecoration.sign, one_fin_two])
  have hp' : d.rep p = -1 := by simp [hd, hp, hneg]
  have hbit : ∀ i, CubeDecoration.bit (false, false, false) i = false := by decide
  refine ⟨d, p, hp', fun i a ha => ?_⟩
  have h : d.vertexCoset (.mk (false, false, false) (.refl _) i) = a := by
    have e : CubeDecoration.line (CubeDecoration.bit (false, false, false) i) i = a :=
      Subtype.ext (by simp [hbit, CubeDecoration.line, CubeDecoration.sign, ha])
    rw [hd', ← e]
    exact (congrArg (b⁻¹ • ·) (hb i)).trans (inv_smul_smul _ _)
  refine ⟨h, ?_, fun e => ?_⟩
  · rw [vertexCoset_smul, h, hp']
    exact congrArg _ (neg_one_mul a)
  · refine CubeDecoration.signMatrix_smul_ne a (.trans ?_ e.symm)
    exact congrArg _ ((congrArg (· * a) hneg).trans (neg_one_mul a))

end Ptolemy.LiftedVertexSanity

namespace Supplements.LiftedVertexSanity

open Matrix Ptolemy VertexCosets

universe u v

variable {n : ℕ}

/-- The source's example, the product of a circle and a 2-sphere: two tetrahedra are glued to each
other along the faces opposite the vertices `1` and `2`, and in each of them the face opposite `3`
is glued to the one opposite `0`, with the orders of the vertices kept. Any matrix `α` is the value
on the loop through the faces opposite `3` and `0` of a decorated representation with the cosets of
`1, α, α², α³` at the vertices of the tetrahedron at the base point, and these multiplied by a power
of `α` at those of any other lifted tetrahedron. -/
theorem exists_vertexCoset_eq_pow (α : SpecialLinearGroup (Fin n) ℂ) :
    let g := CircleTimesSphere.gluing
    (∀ t, g.partner (t, 1) = (!t, 1) ∧ g.partner (t, 2) = (!t, 2) ∧ g.partner (t, 3) = (t, 0)) ∧
    (∀ f b c, b ≠ f.2 → c ≠ f.2 → b < c → g.vertexMap f b < g.vertexMap f c) ∧
    ∃ d : DecoratedRepresentation g (ContinuousMap.id ↥(g.idealVerticesᶜ)) (g.centre false) n,
      d.rep (FundamentalGroup.fromPath (.mk (g.crossing (false, 3)))) = α ∧
      (∀ i : Fin 4, d.vertexCoset (.mk false (.refl _) i) =
        (α ^ (i : ℕ) : SpecialLinearGroup (Fin n) ℂ)) ∧
      ∀ t ξ, ∃ k : ℤ, ∀ i : Fin 4, d.vertexCoset (.mk t ξ i) =
        (α ^ k * α ^ (i : ℕ) : SpecialLinearGroup (Fin n) ℂ) :=
  ⟨by decide, CircleTimesSphere.gluing_isOrdered, CircleTimesSphere.exists_decoration α⟩

/-- The source's coordinates in this example, for matrices of size two: at the edge from the vertex
`i` to the vertex `j` stands the lower left entry of the power `j - i` of `α`. The decoration is
generic exactly if these entries are not zero. -/
theorem exists_vertexCoset_eq_pow_hasCoordinates (α : SpecialLinearGroup (Fin 2) ℂ) :
    let g := CircleTimesSphere.gluing
    ∃ d : DecoratedRepresentation g (ContinuousMap.id ↥(g.idealVerticesᶜ)) (g.centre false) 2,
      d.rep (FundamentalGroup.fromPath (.mk (g.crossing (false, 3)))) = α ∧
      (∀ i : Fin 4, d.vertexCoset (.mk false (.refl _) i) =
        (α ^ (i : ℕ) : SpecialLinearGroup (Fin 2) ℂ)) ∧
      (∃ c, d.HasCoordinates c ∧ ∀ t (i j : Fin 4) (p : Index 2), i < j →
        p.1 = (fun k => if k = i ∨ k = j then 1 else 0) →
          c t p = (α ^ (j - i : ℕ) : SpecialLinearGroup (Fin 2) ℂ) 1 0) ∧
      (d.IsGeneric ↔ α 1 0 ≠ 0 ∧ α.1.trace ≠ 0 ∧ α.1.trace ≠ 1 ∧ α.1.trace ≠ -1) := by
  obtain ⟨d, h1, h2, h3, h4⟩ := CircleTimesSphere.exists_decoration_two α
  refine ⟨d, h1, h2, ⟨_, h3, fun _ i j p hij hp => ?_⟩, h4⟩
  rw [CircleTimesSphere.coordinates, hp]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | simp [CircleTimesSphere.pow_apply_two, CircleTimesSphere.pow_apply_three]

/-- A cusp. Three tetrahedra round an edge have six outer faces, which are glued in pairs with the
orders of the vertices kept. A generic decorated representation gives the coset `N` to a vertex that
is fixed by a loop with the value `1 1, 0 1`. -/
theorem exists_vertexCoset_eq_one :
    let g := TorusCusp.gluing
    (g.partner = fun f => ![![(0, 3), (1, 2), (2, 1), (0, 0)], ![(2, 3), (2, 2), (0, 1), (2, 0)],
      ![(1, 3), (0, 2), (1, 1), (1, 0)]] f.1 f.2) ∧
    (∀ f b c, b ≠ f.2 → c ≠ f.2 → b < c → g.vertexMap f b < g.vertexMap f c) ∧
    ∃ (d : DecoratedRepresentation g (ContinuousMap.id ↥(g.idealVerticesᶜ)) (g.centre 1) 2)
      (v : LiftedVertex g (ContinuousMap.id ↥(g.idealVerticesᶜ)) (g.centre 1))
      (p : FundamentalGroup ↥(g.idealVerticesᶜ) (g.centre 1)),
      d.IsGeneric ∧ d.vertexCoset v = (1 : SpecialLinearGroup (Fin 2) ℂ) ∧ p • v = v ∧
        (d.rep p).1 = !![1, 1; 0, 1] :=
  ⟨rfl, TorusCusp.gluing_isOrdered, TorusCusp.exists_decoration⟩

variable {Y : Type u} [TopologicalSpace Y] {τ : Type v} {g : TetrahedralGluing τ}
  {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y}

/-- The cosets multiplied from the left by a matrix are those of a decoration of the conjugate
representation. -/
theorem existsUnique_conj (d : DecoratedRepresentation g ι y₀ n)
    (a : SpecialLinearGroup (Fin n) ℂ) :
    ∃! d' : DecoratedRepresentation g ι y₀ n,
      (∀ p, d'.rep p = a * d.rep p * a⁻¹) ∧ ∀ v, d'.vertexCoset v = a • d.vertexCoset v := by
  obtain ⟨d', ⟨h, h'⟩, hd'⟩ := (Ptolemy.LiftedVertexSanity.existsUnique_decoratedRepresentation
    ((MulAut.conj a).toMonoidHom.comp d.rep) fun v => a • d.vertexCoset v).2 fun p v => by
      rw [Ptolemy.LiftedVertexSanity.vertexCoset_smul, smul_smul, smul_smul]
      simp
  exact ⟨d', ⟨fun p => congrArg (· p) h, congrFun h'⟩, fun e he =>
    hd' e ⟨MonoidHom.ext he.1, funext he.2⟩⟩

/-- A decoration of a given representation is determined by its cosets at one lift of each
vertex. -/
theorem eq_of_vertexCoset_eq {d d' : DecoratedRepresentation g ι y₀ n} (hρ : d.rep = d'.rep)
    {S : Set (LiftedVertex g ι y₀)} (hS : ∀ v, ∃ p : FundamentalGroup Y y₀, p • v ∈ S)
    (h : ∀ v ∈ S, d.vertexCoset v = d'.vertexCoset v) : d = d' :=
  VertexCosets.eq_of_vertexCoset_eq hρ hS h

/-- Multiplying the cosets from the right by elements of the normaliser of `N`, the same at all
lifts of a vertex, gives a decoration of the same representation. -/
theorem existsUnique_mul_normalizer (d : DecoratedRepresentation g ι y₀ n)
    (x : LiftedVertex g ι y₀ → SpecialLinearGroup (Fin n) ℂ)
    (hx : ∀ v, x v ∈ Subgroup.normalizer (unipotentSubgroup n : Set (SpecialLinearGroup (Fin n) ℂ)))
    (hp : ∀ (p : FundamentalGroup Y y₀) v, x (p • v) = x v) :
    ∃! d' : DecoratedRepresentation g ι y₀ n, d'.rep = d.rep ∧
      ∀ v (a : SpecialLinearGroup (Fin n) ℂ), d.vertexCoset v = a →
        d'.vertexCoset v = (a * x v : SpecialLinearGroup (Fin n) ℂ) := by
  let x' : VertexOrbit g ι y₀ → RightNormalizer n := fun o =>
    ⟨.op (x o.out), Subgroup.mem_op.2 (hx _)⟩
  have h : ∀ v (a : SpecialLinearGroup (Fin n) ℂ), d.vertexCoset v = a →
      (scale x' d).vertexCoset v = (a * x v : SpecialLinearGroup (Fin n) ℂ) := fun v a ha => by
    obtain ⟨p, hv⟩ := exists_smul_out v
    rw [vertexCoset_scale, ha, ← hv, hp, hv]
    rfl
  refine ⟨scale x' d, ⟨rfl, h⟩, fun e ⟨he, he'⟩ => ?_⟩
  refine eq_of_vertexCoset_eq he (S := Set.univ) (fun _ => ⟨1, trivial⟩) fun v _ => ?_
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (d.vertexCoset v)
  rw [he' v a ha.symm, h v a ha.symm]

/-- If every vertex is fixed by a loop whose value is conjugate to a regular unipotent matrix, any
two decorations of the representation differ in this way. -/
theorem exists_mul_normalizer {d d' : DecoratedRepresentation g ι y₀ n} (hρ : d.rep = d'.rep)
    (hreg : ∀ v : LiftedVertex g ι y₀, ∃ (p : FundamentalGroup Y y₀)
      (b : SpecialLinearGroup (Fin n) ℂ), p • v = v ∧ b⁻¹ * d.rep p * b ∈ unipotentSubgroup n ∧
        ∀ i j : Fin n, (i : ℕ) + 1 = j → (b⁻¹ * d.rep p * b) i j ≠ 0) :
    ∃ x : LiftedVertex g ι y₀ → SpecialLinearGroup (Fin n) ℂ,
      (∀ v, x v ∈
        Subgroup.normalizer (unipotentSubgroup n : Set (SpecialLinearGroup (Fin n) ℂ))) ∧
      (∀ (p : FundamentalGroup Y y₀) v, x (p • v) = x v) ∧
      ∀ v (a : SpecialLinearGroup (Fin n) ℂ), d.vertexCoset v = a →
        d'.vertexCoset v = (a * x v : SpecialLinearGroup (Fin n) ℂ) := by
  obtain ⟨_, h, -, ht⟩ := exists_mulAction (g := g) (ι := ι) (y₀ := y₀) (n := n)
  obtain ⟨x, rfl⟩ := ht d d' hρ fun v => let ⟨p, b, hp, hb⟩ := hreg v; ⟨p, hp, b, hb⟩
  refine ⟨fun v => (x (Quotient.mk'' v)).1.unop, fun v => Subgroup.mem_op.1 (x _).2,
    fun p v => congrArg (fun o => (x o).1.unop) (mk_smul p v), fun v a ha => ?_⟩
  rw [(h x d).2 v, ha]
  rfl

end Supplements.LiftedVertexSanity
