/-
Tests of the adjoint torsion with respect to curves on tori.
-/
import Canon.Torsion.Adjoint
import Canon.KnotResurgence.OctahedralSplitting.Sanity
import Canon.KnotResurgence.ShapeHolonomy.Sanity
import Canon.Lemmas.FurtherTheory.KnotResurgence.OneBlockTorsion
import Canon.Lemmas.Torsion.AdjointChoices
import Canon.Lemmas.Torsion.TwoTerm
import Canon.Lemmas.Triangulation.ThetaCircleThin
import Canon.Lemmas.Triangulation.ThetaCircleUnique
import Canon.Lemmas.Triangulation.TriangleFibre

/-!
# Tests for `TriangulationB.IsAdjointTorsion`

* `Hyperbolic.adjointPSL` is conjugation, is injective and has the expected values.
* The product of the theta graph and the circle, with the representation onto the four group,
  has a torsion with respect to curves on its three tori.
* A torsion is not zero, and its opposite is one; curves may move by free homotopies inside the
  surfaces; replacing curves by multiples multiplies it by the multiplicities; without curves it
  is the torsion of an acyclic complex.
* Lifts, orders of the bases, parallel vectors and orientations change it at most by a sign; on
  the theta graph times the circle all values computed with the circuits agree up to sign.
* The exterior of the hyperbolic link of one block, with the holonomy of its complete structure
  and curves around its three cusps, has the torsions `32 i` and `-32 i` and no other.
* There is none for a trivial representation, for curves outside the surfaces, or for surfaces
  that are too thin.
-/

noncomputable section

open CategoryTheory Matrix Set
open scoped MatrixGroups unitInterval

namespace Hyperbolic.AdjointSanity

/-- The traceless matrix with the coordinates `(a, b, c)`. -/
def traceless (x : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![x 1, x 0; x 2, -x 1]

/-- The adjoint representation is conjugation of traceless matrices. -/
theorem traceless_adjointPSL (g : SL(2, ℂ)) (x : Fin 3 → ℂ) :
    traceless ((adjointPSL (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * traceless x *
        ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hg := g.2
  rw [Matrix.det_fin_two] at hg
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  show traceless (adjointMatrixHom g *ᵥ x) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceless, adjointMatrixHom, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_two] <;>
    ring

/-- On a diagonal element it scales the coordinates by `λ²`, `1` and `λ⁻²`. -/
theorem adjointPSL_diagonal (l : ℂˣ)
    (g : SL(2, ℂ)) (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![(l : ℂ), 0; 0, ((l⁻¹ : ℂˣ) : ℂ)]) :
    (adjointPSL (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.diagonal ![(l : ℂ) ^ 2, 1, ((l⁻¹ : ℂˣ) : ℂ) ^ 2] := by
  show adjointMatrixHom g = _
  have e : ∀ i j, g i j = !![(l : ℂ), 0; 0, ((l⁻¹ : ℂˣ) : ℂ)] i j := fun i j => by rw [← hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjointMatrixHom, e]

/-- A unipotent element moves the third axis to the first two. -/
theorem adjointPSL_unipotent (t : ℂ) (g : SL(2, ℂ))
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![1, t; 0, 1]) :
    (adjointPSL (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
      ![0, 0, 1] = ![-t ^ 2, t, 1] := by
  show adjointMatrixHom g *ᵥ _ = _
  have e : ∀ i j, g i j = !![(1 : ℂ), t; 0, 1] i j := fun i j => by rw [← hg]
  ext i
  fin_cases i <;> simp [adjointMatrixHom, e, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- It is faithful on `PSL(2, ℂ)`. -/
theorem adjointPSL_injective : Function.Injective adjointPSL := by
  refine (injective_iff_map_eq_one _).2 fun q => QuotientGroup.induction_on q fun g hq => ?_
  rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
  have h : adjointMatrixHom g = 1 := congrArg Units.val hq
  have hentry := fun i j => congrFun (congrFun h i) j
  have hb : g 0 1 = 0 := by simpa [adjointMatrixHom] using hentry 0 2
  have hc : g 1 0 = 0 := by simpa [adjointMatrixHom] using hentry 2 0
  have ha : g 0 0 ^ 2 = 1 := by simpa [adjointMatrixHom] using hentry 0 0
  have hdet := g.2
  rw [Matrix.det_fin_two, hb, zero_mul, sub_zero] at hdet
  have hd : g 1 1 = g 0 0 := by
    linear_combination (g 0 0) * hdet - (g 1 1) * ha
  refine ⟨g 0 0, by rw [Fintype.card_fin]; exact ha, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb, hc, hd]

theorem adjointPSL_halfTurn_false :
    adjointPSL (ThetaCircle.halfTurn false : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      ThetaCircle.spectral.toHomUnits ThetaCircle.firstSigns := by
  refine Units.ext ?_
  show adjointMatrixHom (ThetaCircle.halfTurn false) = ThetaCircle.spectral ThetaCircle.firstSigns
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjointMatrixHom, ThetaCircle.halfTurn, ThetaCircle.spectral, ThetaCircle.firstSigns]

theorem adjointPSL_halfTurn_true :
    adjointPSL (ThetaCircle.halfTurn true : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      ThetaCircle.spectral.toHomUnits ThetaCircle.secondSigns := by
  refine Units.ext ?_
  show adjointMatrixHom (ThetaCircle.halfTurn true) = ThetaCircle.spectral ThetaCircle.secondSigns
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjointMatrixHom, ThetaCircle.halfTurn, ThetaCircle.spectral, ThetaCircle.secondSigns]

end Hyperbolic.AdjointSanity

namespace TriangulationB.AdjointSanity

open ThetaCircle in
/-- The theta graph times the circle has a torsion with respect to the circuits in its tori. -/
theorem exists_isAdjointTorsion_thetaCircle :
    ∃ (μ : Fin 3 → C(Circle, Space)) (τ : ℂ),
      IsAdjointTorsion fourGroupHom surface μ τ := by
  obtain ⟨γ, N, e, h, u, c, ε, z₁, z₂, hA, hu, hp, hc, hz⟩ :=
    exists_torsionData Hyperbolic.adjointPSL Hyperbolic.AdjointSanity.adjointPSL_halfTurn_false
      Hyperbolic.AdjointSanity.adjointPSL_halfTurn_true
  refine ⟨c, _, ThetaCircle.triangulation, γ, N, e, h, u, circuitLength,
    circuit, c, ε, z₁, z₂, hA, hu, hp,
    fun i => ⟨(hc i).1, ContinuousMap.HomotopicWith.refl _ (fun θ => (hc i).2.1 θ |>.elim
      fun k hk => mem_surface_of_mem_edge i k hk), ?_⟩,
    hz, rfl⟩
  exact (hc i).2.2

open ThetaCircle in
/-- The first circuit, started at any other vertex, is an edge loop. -/
theorem exists_isEdgeLoop_rotated :
    ∃ c : C(Circle, Space),
      ThetaCircle.triangulation.IsEdgeLoop (surface 0) (![3, 6, 0] : Fin 3 → Fin 12) c := by
  have hf : ∀ k : Fin 3, IsFace {![3, 6, 0] k, ![3, 6, 0] (k + 1)} ∧
      InSurface 0 {![3, 6, 0] k, ![3, 6, 0] (k + 1)} := by decide +kernel
  obtain ⟨c, hc, -⟩ := ThetaCircle.triangulation.exists_polygonLoop (![3, 6, 0] : Fin 3 → Fin 12)
    fun k => (hf k).1
  refine ⟨c, fun k => ⟨(hf k).1, (carrier_subset_iff 0 (hf k).1).2 (hf k).2, ?_, fun s => ?_⟩⟩
  · have e := hc k 0
    rw [Path.source] at e
    simpa using e
  · rw [hc k s]
    refine ⟨_, ?_, rfl⟩
    show (1 - (s : ℝ)) • _ + (s : ℝ) • _ ∈ AbstractSimplicialComplex.closedFace _
    rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex]
    exact AbstractSimplicialComplex.convex_closedFace _
      (AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_insert_self _ _))
      (AbstractSimplicialComplex.single_mem_closedFace
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)

open ThetaCircle in
/-- The chain of that loop has the vector on the edge from `3` to `6`. -/
theorem edgeLoopChain_rotated :
    ThetaCircle.triangulation.edgeLoopChain (![3, 6, 0] : Fin 3 → Fin 12)
      (fun _ => axis 0) (edgeCell 23, 1) = 1 := by
  have h : ∀ k : Fin 3, (Certificate.edges 23 = {![3, 6, 0] k, ![3, 6, 0] (k + 1)}) ↔ k = 0 := by
    decide +kernel
  show ∑ k : Fin 3, (if Certificate.edges 23 = _ then _ else _) = _
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [axis]

open ThetaCircle in
/-- Where the loop runs down, from `6` to `0`, the chain has minus the vector. -/
theorem edgeLoopChain_rotated_descending :
    ThetaCircle.triangulation.edgeLoopChain (![3, 6, 0] : Fin 3 → Fin 12)
      (fun _ => axis 0) (edgeCell 5, 1) = -1 := by
  have h : ∀ k : Fin 3, (Certificate.edges 5 = {![3, 6, 0] k, ![3, 6, 0] (k + 1)}) ↔ k = 1 := by
    decide +kernel
  show ∑ k : Fin 3, (if Certificate.edges 5 = _ then _ else _) = _
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [axis]

variable {X : Type*} [TopologicalSpace X] {x₀ : X}
  {ρ : FundamentalGroup X x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  {n : ℕ} {A : Fin n → Set X} {μ : Fin n → C(Circle, X)} {τ : ℂ}

/-- The chain of an edge loop with a parallel vector is a cycle: the edge from `v k` to `v (k + 1)`
has the vector of `v (k + 1)` less that of `v k` as boundary, whichever way it is oriented. -/
theorem twistedBoundary_edgeLoopChain (T : TriangulationB X)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {m : ℕ} (v : Fin (m + 1) → Fin T.numVertices)
    (u : Fin T.numVertices → Fin 3 → ℂ) (hv : ∀ k, {v k, v (k + 1)} ∈ T.faces)
    (hp : ∀ x y, {x, y} ∈ T.faces →
      ((Hyperbolic.adjointPSL (ρ (T.edgeLoop γ x y)) : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ u x = u y) :
    T.twistedBoundary (Hyperbolic.adjointPSL.comp ρ) γ 0 *ᵥ T.edgeLoopChain v u = 0 := by
  classical
  funext p
  let δ : Fin T.numVertices → ℂ := fun x => if p.1.1 = {x} then u x p.2 else 0
  have key : ∀ a b, a < b → {a, b} ∈ T.faces →
      (∑ q : T.Simplex 1 × Fin 3, T.twistedBoundary (Hyperbolic.adjointPSL.comp ρ) γ 0 p q *
        if q.1.1 = {a, b} then u (q.1.vertex 0) q.2 else 0) = δ b - δ a := by
    intro a b hab hf
    let e : T.Simplex 1 := ⟨{a, b}, hf, Finset.card_pair hab.ne⟩
    have he : ∀ q : T.Simplex 1, q.1 = ({a, b} : Finset _) ↔ q = e :=
      fun q => ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
    simp only [he, mul_ite, mul_zero, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single e (fun q _ hq => by simp [hq]) (by simp)]
    simp only [if_true, e.vertex_zero_of_eq_pair hab rfl]
    by_cases hb : p.1.1 = {b}
    · have ha : p.1.1 ≠ {a} := fun h => hab.ne (Finset.singleton_inj.1 (h.symm.trans hb))
      simp only [T.twistedBoundary_edge_target _ γ hab p (e, _) rfl hb, δ, if_pos hb, if_neg ha,
        sub_zero]
      rw [← hp a b hf]
      rfl
    by_cases ha : p.1.1 = {a}
    · simp [T.twistedBoundary_edge_source _ γ hab p (e, _) rfl ha, δ, if_neg hb, if_pos ha]
    · have h0 : ∀ w ∈ e.1, e.1.erase w ≠ p.1.1 := by
        intro w hw he'
        rcases Finset.mem_insert.1 hw with h | h
        · subst h
          exact hb (he'.symm.trans (Finset.erase_insert (by simp [hab.ne])))
        · rw [Finset.mem_singleton] at h
          subst h
          exact ha (he'.symm.trans ((Finset.erase_insert_of_ne hab.ne).trans (by simp)))
      simp [T.twistedBoundary_apply_of_forall_ne _ γ 0 p (e, _) h0, δ, if_neg ha, if_neg hb]
  have hterm : ∀ k, (∑ q : T.Simplex 1 × Fin 3,
      T.twistedBoundary (Hyperbolic.adjointPSL.comp ρ) γ 0 p q * if q.1.1 = {v k, v (k + 1)} then
        (if v k < v (k + 1) then 1 else -1) * u (q.1.vertex 0) q.2 else 0) =
        δ (v (k + 1)) - δ (v k) := by
    intro k
    rcases lt_trichotomy (v k) (v (k + 1)) with h | h | h
    · simp only [if_pos h, one_mul]
      exact key _ _ h (hv k)
    · rw [h, sub_self]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg fun e => ?_, mul_zero]
      have := q.1.2.2
      rw [e] at this
      simp at this
    · simp only [if_neg h.not_gt, Finset.pair_comm (v k), neg_one_mul]
      rw [← neg_sub (δ (v k)), ← key _ _ h (Finset.pair_comm (v k) (v (k + 1)) ▸ hv k),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
  show ∑ q, _ * T.edgeLoopChain v u q = 0
  simp only [edgeLoopChain, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun k _ => hterm k).trans ?_
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.2 (Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) fun k => δ (v k))

/-- Above the number of vertices there are no simplices, hence no chains. -/
theorem eq_zero_of_numVertices_le (T : TriangulationB X) {N : ℕ → ℕ}
    (e : ∀ k, T.Simplex k × Fin 3 ≃ Fin (N k)) {k : ℕ} (hk : T.numVertices < k) : N k = 0 := by
  have : IsEmpty (T.Simplex k) := ⟨fun s => by
    have h1 := Finset.card_le_univ s.1
    rw [Fintype.card_fin, s.2.2] at h1
    omega⟩
  have := Fintype.card_congr (e k)
  simpa using this.symm

/-- A torsion is not zero. -/
theorem isAdjointTorsion_ne_zero (hτ : IsAdjointTorsion ρ A μ τ) : τ ≠ 0 := by
  obtain ⟨T, γ, N, e, h, u, m, v, c, ε, z₁, z₂, -, -, -, -, -, rfl⟩ := hτ
  exact Torsion.torsion_ne_zero _ _ h T.numVertices fun k => eq_zero_of_numVertices_le T e

/-- The order of the simplices is free, so the opposite of a torsion is one. -/
theorem isAdjointTorsion_neg (hτ : IsAdjointTorsion ρ A μ τ) : IsAdjointTorsion ρ A μ (-τ) := by
  obtain ⟨T, γ, N, e, h, u, m, v, c, ε, z₁, z₂, h1, h2, h3, h4, h5, rfl⟩ := hτ
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨x⟩ := T.nonempty_fin_numVertices
  let p : T.Simplex 0 := ⟨{x}, T.complex.singleton_mem x, Finset.card_singleton x⟩
  let s := Equiv.swap (e 0 (p, 0)) (e 0 (p, 1))
  let e' := Function.update e 0 ((e 0).trans s)
  refine ⟨T, γ, N, e', h, u, m, v, c, ε, z₁, z₂, h1, h2, h3, h4, h5, ?_⟩
  rw [Torsion.torsion_chain_basis_change _ (T.twistedBasis _ γ e) (T.twistedBasis _ γ e') h
    T.numVertices fun k => eq_zero_of_numVertices_le T e, Finset.prod_eq_single_of_mem 0 (by simp)
    fun k _ hk => ?_]
  · have hd : T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e 0 =
        T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e' 0 ∘ s := by
      funext i
      let b := Pi.basisFun ℂ (T.Simplex 0 × Fin 3)
      refine (b.reindex_apply (e 0) i).trans (Eq.trans ?_ (b.reindex_apply (e' 0) (s i)).symm)
      simp [e']
    rw [hd, AlternatingMap.map_perm, Module.Basis.det_self,
      Equiv.Perm.sign_swap ((e 0).injective.ne (by simp))]
    simp
  · have hd : T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e k =
        T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e' k := by
      simp only [twistedBasis, e', Function.update_of_ne hk]
      rfl
    simp [hd, Module.Basis.det_self]

/-- The curves may move by free homotopies inside the surfaces. -/
theorem isAdjointTorsion_congr_homotopic {ν : Fin n → C(Circle, X)}
    (hτ : IsAdjointTorsion ρ A μ τ)
    (h : ∀ i, (μ i).HomotopicWith (ν i) fun l => ∀ θ, l θ ∈ A i) :
    IsAdjointTorsion ρ A ν τ := by
  obtain ⟨T, γ, N, e, hb, u, m, v, c, ε, z₁, z₂, h1, h2, h3, h4, h5, h6⟩ := hτ
  exact ⟨T, γ, N, e, hb, u, m, v, c, ε, z₁, z₂, h1, h2, h3,
    fun i => ⟨(h4 i).1, (h4 i).2.1.trans (h i), (h4 i).2.2⟩, h5, h6⟩

/-- The curves lie in the surfaces. -/
theorem not_isAdjointTorsion_of_notMem {i : Fin n} {θ : Circle} (h : μ i θ ∉ A i) :
    ¬IsAdjointTorsion ρ A μ τ := by
  rintro ⟨T, γ, N, e, hb, u, m, v, c, ε, z₁, z₂, -, -, -, h4, -, -⟩
  obtain ⟨H⟩ := (h4 i).2.1
  refine h ?_
  have := H.prop 1 θ
  simpa using this

/-- A surface on which a continuous function takes no value three times carries none. -/
theorem not_isAdjointTorsion_of_twoToOne {i : Fin n} (g : X → ℝ) (hg : ContinuousOn g (A i))
    (h : ∀ a ∈ A i, ∀ b ∈ A i, ∀ c ∈ A i, g a = g b → g b = g c → a = b ∨ b = c ∨ a = c) :
    ¬IsAdjointTorsion ρ A μ τ := by
  rintro ⟨T, γ, N, e, hb, u, m, v, c, ε, z₁, z₂, -, -, -, h4, h5, -⟩
  have hε : ∀ s, ε i s = 0 := fun s => ((h4 i).2.2 s).2 fun hs => by
    obtain ⟨a, ha, b, hb', d, hd, e1, e2, n1, n2, n3⟩ :=
      T.exists_three_points_of_continuousOn s (hg.mono hs)
    rcases h a (hs ha) b (hs hb') d (hs hd) e1 e2 with e | e | e
    exacts [n1 e, n2 e, n3 e]
  obtain ⟨-, -, hz, hclass⟩ := h5 i
  have hz0 : z₂ i = 0 := by
    refine Torsion.iCycles_injective _ 2 ?_
    rw [hz, map_zero]
    funext q
    simp only [hε, Int.cast_zero, zero_mul]
    rfl
  rw [hz0, map_zero] at hclass
  exact (hb 2).ne_zero _ hclass.symm

/-- The signs on the triangles of a surface in a torsion make them a fundamental cycle: at each
edge the signed incidences cancel. -/
theorem signed_incidence_eq_zero {T : TriangulationB X}
    {γ : ∀ x, Path.Homotopic.Quotient x₀ x} {A : Set X} {u : Fin T.numVertices → Fin 3 → ℂ}
    {ε : T.Simplex 2 → ℤ} (hε : T.IsTriangleSigning A ε) (hu : ∀ x, T.vertex x ∈ A → u x ≠ 0)
    (hp : ∀ x y, {x, y} ∈ T.faces → T.carrier {x, y} ⊆ A →
      ((Hyperbolic.adjointPSL (ρ (T.edgeLoop γ x y)) : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ u x = u y)
    (hz : T.twistedBoundary (Hyperbolic.adjointPSL.comp ρ) γ 1 *ᵥ
      (fun q => (ε q.1 : ℂ) * u (q.1.vertex 0) q.2) = 0) (e : T.Simplex 1) :
    ∑ s : T.Simplex 2, ∑ v ∈ s.1,
      (if s.1.erase v = e.1 then (-1) ^ (s.1.filter (· < v)).card * ε s else 0) = 0 := by
  classical
  have hmem : ∀ {d : ℕ} (s : T.Simplex d), s.vertex 0 ∈ s.1 :=
    fun s => Finset.orderEmbOfFin_mem _ _ _
  have hterm : ∀ s : T.Simplex 2, ∀ v ∈ s.1, s.1.erase v = e.1 → ∀ a,
      (ε s : ℂ) * ((Hyperbolic.adjointPSL (ρ (T.edgeLoop γ (s.vertex 0) (e.vertex 0))) :
        Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u (s.vertex 0)) a = (ε s : ℂ) * u (e.vertex 0) a := by
    intro s v _ hse a
    by_cases hA : T.carrier s.1 ⊆ A
    · have hsub : ({s.vertex 0, e.vertex 0} : Finset _) ⊆ s.1 :=
        Finset.insert_subset (hmem _) (Finset.singleton_subset_iff.2
          (Finset.mem_of_mem_erase (by rw [hse]; exact hmem _)))
      rw [hp _ _ (T.down_closed _ s.2.1 _ hsub (Finset.insert_nonempty _ _))
        (fun x hx => hA ?_)]
      obtain ⟨p, hp', rfl⟩ := hx
      exact ⟨p, AbstractSimplicialComplex.closedFace_mono hsub hp', rfl⟩
    · rw [(hε s).2 hA]
      simp
  have hsum : ∀ a, ((∑ s : T.Simplex 2, ∑ v ∈ s.1,
      (if s.1.erase v = e.1 then (-1) ^ (s.1.filter (· < v)).card * ε s else 0) : ℤ) : ℂ) *
        u (e.vertex 0) a = 0 := by
    intro a
    have h0 := congrFun hz (e, a)
    simp only [Pi.zero_apply] at h0
    rw [← h0]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Int.cast_sum, Finset.sum_mul,
      twistedBoundary]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    split_ifs with h
    · have key := hterm s v hv h a
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum] at key
      push_cast
      rw [mul_assoc, ← key, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [MonoidHom.comp_apply]
      ring
    · simp
  by_cases hA : ∃ s : T.Simplex 2, T.carrier s.1 ⊆ A ∧ e.1 ⊆ s.1
  · obtain ⟨s, hsA, hes⟩ := hA
    have hv : T.vertex (e.vertex 0) ∈ A := hsA ⟨T.complex.vertex (e.vertex 0), by
      show (T.complex.vertex (e.vertex 0) : Fin T.numVertices → ℝ) ∈
        AbstractSimplicialComplex.closedFace s.1
      rw [AbstractSimplicialComplex.coe_vertex]
      exact AbstractSimplicialComplex.single_mem_closedFace (hes (hmem e)), rfl⟩
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (hu _ hv)
    exact_mod_cast (mul_eq_zero.1 (hsum a)).resolve_right ha
  · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun v _ => ?_
    split_ifs with h
    · rw [(hε s).2 fun hs => hA ⟨s, hs, h ▸ Finset.erase_subset _ _⟩, mul_zero]
    · rfl

/-- Without curves it is the torsion of an acyclic twisted complex. -/
theorem isAdjointTorsion_zero_iff {A : Fin 0 → Set X} {μ : Fin 0 → C(Circle, X)} :
    IsAdjointTorsion ρ A μ τ ↔
      IsSimplicialTorsion x₀ (Hyperbolic.adjointPSL.comp ρ) τ ∧ τ ≠ 0 := by
  have key : ∀ {C : ChainComplex (ModuleCat.{0} ℂ) ℕ} {N : ℕ → ℕ}
      (b : ∀ k, Module.Basis (Fin (N k)) ℂ (C.X k)) {r : ℕ → ℕ}
      (h : ∀ k, Module.Basis (Fin (r k)) ℂ (C.homology k)), (∀ k, r k = 0) →
      Torsion.acyclicTorsion C b = Torsion.torsion C b h := by
    intro C N b r h hr
    obtain rfl : r = fun _ => 0 := funext hr
    exact Torsion.acyclicTorsion_eq_torsion b h
  constructor
  · intro hτ
    refine ⟨?_, isAdjointTorsion_ne_zero hτ⟩
    obtain ⟨T, γ, N, e, h, u, m, v, c, ε, z₁, z₂, -, -, -, -, -, rfl⟩ := hτ
    exact ⟨T, γ, N, e, key _ h fun k => ite_self 0⟩
  · rintro ⟨⟨T, γ, N, e, rfl⟩, hne⟩
    have hac : (T.twistedChainComplex (Hyperbolic.adjointPSL.comp ρ) γ).Acyclic := by
      by_contra hC
      exact hne (Torsion.acyclicTorsion_of_not_acyclic _ hC)
    refine ⟨T, γ, N, e, fun k => (Torsion.emptyHomologyBasis _ hac k).reindex
      (finCongr (ite_self 0).symm), Fin.elim0, Fin.elim0, fun i => i.elim0, Fin.elim0, Fin.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, key _ _ fun k => ite_self 0⟩

/-- A trivial representation has no torsion: the homology in degree zero does not vanish. -/
theorem not_isAdjointTorsion_one [Nonempty X] :
    ¬IsAdjointTorsion (1 : FundamentalGroup X x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      A μ τ := by
  classical
  rintro ⟨T, γ, N, e, h, -⟩
  set ρ' := Hyperbolic.adjointPSL.comp
    (1 : FundamentalGroup X x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) with hρ'
  have hsub : Subsingleton ((T.twistedChainComplex ρ' γ).homology 0) := by
    have : IsEmpty (Fin (if (0 : ℕ) = 1 ∨ (0 : ℕ) = 2 then n else 0)) :=
      ⟨fun i => by simpa using i.2⟩
    exact (h 0).repr.toEquiv.subsingleton
  obtain ⟨v⟩ := T.nonempty_fin_numVertices
  let p₀ : T.Simplex 0 := ⟨{v}, T.complex.singleton_mem v, Finset.card_singleton v⟩
  let x : T.Simplex 0 × Fin 3 → ℂ := fun p => if p = (p₀, 0) then 1 else 0
  obtain ⟨y, hy⟩ := Torsion.exists_cycle_zero (T.twistedChainComplex ρ' γ) x
  obtain ⟨b, hb⟩ := (Torsion.homologyπ_eq_zero_iff _ 0 y).1 (Subsingleton.elim _ _)
  rw [hy] at hb
  have hd : ((T.twistedChainComplex ρ' γ).d 1 0).hom b = T.twistedBoundary ρ' γ 0 *ᵥ b := by
    unfold twistedChainComplex
    simp only
    rfl
  rw [hd] at hb
  have hcol : ∀ q : T.Simplex 1 × Fin 3,
      ∑ p : T.Simplex 0, T.twistedBoundary ρ' γ 0 (p, 0) q = 0 := by
    rintro ⟨q, j⟩
    have hone : ∀ g, (ρ' g : Matrix (Fin 3) (Fin 3) ℂ) = 1 := fun g => by simp [hρ']
    obtain ⟨a, b, hab, hq⟩ := Finset.card_eq_two.1 q.2.2
    simp only [twistedBoundary, hone]
    rw [Finset.sum_comm]
    have hsum : ∀ w ∈ q.1, ∑ p : T.Simplex 0, (if q.1.erase w = p.1 then
        (-1 : ℂ) ^ (q.1.filter (· < w)).card * (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 j else 0) =
        (-1 : ℂ) ^ (q.1.filter (· < w)).card * (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 j := by
      intro w hw
      have hface : q.1.erase w ∈ T.complex.faces ∧ (q.1.erase w).card = 0 + 1 := by
        have hc : (q.1.erase w).card = 1 := by rw [Finset.card_erase_of_mem hw, q.2.2]
        exact ⟨(T.complex.isRelLowerSet_faces q.2.1).2 (Finset.erase_subset _ _)
          (Finset.card_pos.1 (by omega)), hc⟩
      rw [Finset.sum_eq_single_of_mem (⟨_, hface⟩ : T.Simplex 0) (Finset.mem_univ _)
        fun p _ hp => if_neg fun e => hp (Subtype.ext e.symm), if_pos rfl]
    rw [Finset.sum_congr rfl hsum, ← Finset.sum_mul, hq, Finset.sum_pair hab]
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · rw [show ({a, b} : Finset _).filter (· < a) = ∅ from by
          simp [Finset.filter_eq_empty_iff, hlt.le],
        show ({a, b} : Finset _).filter (· < b) = {a} from by
          ext z
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h⟩
            exacts [rfl, absurd h (lt_irrefl _)]
          · rintro rfl
            exact ⟨Or.inl rfl, hlt⟩]
      simp
    · rw [show ({a, b} : Finset _).filter (· < b) = ∅ from by
          simp [Finset.filter_eq_empty_iff, hlt.le],
        show ({a, b} : Finset _).filter (· < a) = {b} from by
          ext z
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h⟩
            exacts [absurd h (lt_irrefl _), rfl]
          · rintro rfl
            exact ⟨Or.inr rfl, hlt⟩]
      simp
  have htot : ∑ p : T.Simplex 0, x (p, 0) = 0 := by
    rw [← hb]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun q _ => by rw [← Finset.sum_mul, hcol, zero_mul]
  simp [x] at htot

/-- Replacing the curves by multiples multiplies the torsion by the multiplicities. -/
theorem isAdjointTorsion_pow (hτ : IsAdjointTorsion ρ A μ τ) (d : Fin n → ℕ) (hd : ∀ i, d i ≠ 0) :
    IsAdjointTorsion ρ A (fun i => (μ i).comp ⟨fun θ => θ ^ d i, by fun_prop⟩)
      ((∏ i, (d i : ℂ)) * τ) := by
  classical
  obtain ⟨T, γ, N, e, h, u, m, v, c, ε, z₁, z₂, h1, h2, h3, h4, h5, rfl⟩ := hτ
  let m' : Fin n → ℕ := fun i => d i * (m i + 1) - 1
  have hm' : ∀ i, m' i + 1 = d i * (m i + 1) := fun i =>
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (mul_ne_zero (hd i) (Nat.succ_ne_zero _)))
  let v' : ∀ i, Fin (m' i + 1) → Fin T.numVertices := fun i k =>
    v i (Fin.ofNat (m i + 1) (k : ℕ))
  have hsucc : ∀ i (k : Fin (m' i + 1)),
      Fin.ofNat (m i + 1) ((k + 1 : Fin (m' i + 1)) : ℕ) = Fin.ofNat (m i + 1) (k : ℕ) + 1 := by
    intro i k
    refine Fin.ext ?_
    simp only [Fin.ofNat, Fin.val_add, Fin.val_one']
    have hdvd : m i + 1 ∣ m' i + 1 := hm' i ▸ dvd_mul_left _ _
    simp [Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd]
  let D : ∀ k, Fin (if k = 1 ∨ k = 2 then n else 0) → ℂˣ := fun k j =>
    if hk : k = 1 then Units.mk0 (d (Fin.cast (by simp [hk]) j) : ℂ) (Nat.cast_ne_zero.2 (hd _))
    else 1
  let h' : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) ℂ
      ((T.twistedChainComplex (Hyperbolic.adjointPSL.comp ρ) γ).homology k) :=
    fun k => (h k).unitsSMul (D k)
  refine ⟨T, γ, N, e, h', u, m', v', fun i => (c i).comp ⟨fun θ => θ ^ d i, by fun_prop⟩, ε,
    fun i => (d i : ℂ) • z₁ i, z₂, h1, h2, h3, fun i => ⟨fun k => ?_, ?_, (h4 i).2.2⟩,
    fun i => ⟨?_, ?_, (h5 i).2.2.1, ?_⟩, ?_⟩
  · set k₀ := Fin.ofNat (m i + 1) (k : ℕ) with hk₀
    obtain ⟨g1, g2, g3, g4⟩ := (h4 i).1 k₀
    have hangle : ∀ s : ℝ,
        Circle.exp (2 * Real.pi * (((k : ℝ) + s) / ((m' i : ℝ) + 1))) ^ d i =
          Circle.exp (2 * Real.pi * (((k₀ : ℝ) + s) / ((m i : ℝ) + 1))) := by
      intro s
      have hpow : ∀ (j : ℕ) (a : ℝ), Circle.exp a ^ j = Circle.exp (j * a) := fun j a => by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, ih, ← Circle.exp_add]; congr 1; push_cast; ring
      have hmod : (k : ℝ) = (k₀ : ℝ) + (((k : ℕ) / (m i + 1) : ℕ) : ℝ) * ((m i : ℝ) + 1) := by
        simp only [hk₀, Fin.ofNat]
        norm_cast
        rw [Nat.mul_comm, Nat.mod_add_div]
      have hden : ((m' i : ℝ) + 1) = d i * ((m i : ℝ) + 1) := by exact_mod_cast hm' i
      have hd' : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hd i)
      rw [hpow, hden, hmod]
      set q := (k : ℕ) / (m i + 1)
      rw [show (d i : ℝ) * (2 * Real.pi * (((k₀ : ℝ) + (q : ℝ) * ((m i : ℝ) + 1) + s) /
          ((d i : ℝ) * ((m i : ℝ) + 1)))) =
        2 * Real.pi * (((k₀ : ℝ) + s) / ((m i : ℝ) + 1)) + 2 * Real.pi * ((q : ℤ) : ℝ) by
          push_cast; field_simp; ring, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
    have hv : v' i (k + 1) = v i (k₀ + 1) := congrArg (v i) (hsucc i k)
    have hv₀ : v' i k = v i k₀ := rfl
    rw [hv, hv₀]
    refine ⟨g1, g2, ?_, fun s => ?_⟩
    · have e := hangle 0
      simp only [add_zero] at e
      show c i _ = _
      simp only [ContinuousMap.coe_mk]
      rw [e]
      exact g3
    · show c i _ ∈ _
      simp only [ContinuousMap.coe_mk]
      rw [hangle]
      exact g4 s
  · obtain ⟨H⟩ := (h4 i).2.1
    refine ⟨{ toHomotopy := ⟨⟨fun p => H (p.1, p.2 ^ d i), by fun_prop⟩, fun θ => ?_, fun θ => ?_⟩,
              prop' := fun t θ => ?_ }⟩
    · exact H.apply_zero _
    · exact H.apply_one _
    · exact H.prop t _
  · rw [map_smul, (h5 i).1]
    funext q
    have hchain : ∀ (g : Fin (m i + 1) → ℂ) (K : ℕ) (_ : K = d i * (m i + 1)),
        ∑ k ∈ Finset.range K, g (Fin.ofNat (m i + 1) k) = (d i : ℂ) * ∑ k, g k := by
      intro g K hK
      subst hK
      induction d i with
      | zero => simp
      | succ j ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Fin.sum_univ_eq_sum_range
          (fun x => g (Fin.ofNat (m i + 1) (j * (m i + 1) + x))) (m i + 1)]
        push_cast
        rw [add_mul, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun x _ => congrArg g (Fin.ext ?_)
        simp [Fin.ofNat, Nat.mod_eq_of_lt x.2]
    let g : Fin (m i + 1) → ℂ := fun k => if q.1.1 = {v i k, v i (k + 1)} then
      (if v i k < v i (k + 1) then 1 else -1) * u i (q.1.vertex 0) q.2 else 0
    show (d i : ℂ) * (∑ k, g k) = ∑ k : Fin (m' i + 1), _
    rw [← hchain g (m' i + 1) (hm' i),
      ← Fin.sum_univ_eq_sum_range (fun k => g (Fin.ofNat (m i + 1) k)) (m' i + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show v' i (k + 1) = v i (Fin.ofNat (m i + 1) (k : ℕ) + 1) from
      congrArg (v i) (hsucc i k)]
  · rw [map_smul, (h5 i).2.1, Module.Basis.unitsSMul_apply, Units.smul_def]
    simp only [D, dif_pos, Units.val_mk0, Fin.cast_eq_self]
  · rw [(h5 i).2.2.2, Module.Basis.unitsSMul_apply]
    simp [D]
  · rw [Torsion.torsion_homology_basis_change _ _ h h' (T.numVertices + 1) fun k hk =>
      eq_zero_of_numVertices_le T e (by omega)]
    congr 1
    have hdet : ∀ k, (h k).det (h' k) = ∏ j, (D k j : ℂ) := fun k => by
      rw [Module.Basis.det_unitsSMul_self]
    have hone : (h 1).det (h' 1) = ∏ i, (d i : ℂ) := by
      rw [hdet]
      refine Fintype.prod_equiv (finCongr (by simp)) _ _ fun j => ?_
      simp [D]
    rw [Finset.prod_eq_single_of_mem 1 (Finset.mem_range.2 (by
      have : Nonempty X := ⟨x₀⟩
      obtain ⟨w⟩ := T.nonempty_fin_numVertices
      have := w.2
      omega)) fun k _ hk => by simp [hdet, D, hk], hone]
    norm_num

open ThetaCircle in
/-- Every torsion of the theta graph times the circle computed with the circuits, whatever the
lifts, orders, bases, parallel vectors and signs of the triangles, is one value or its
negative. -/
theorem exists_forall_eq_or_neg_thetaCircle :
    ∃ τ₀ : ℂ, τ₀ ≠ 0 ∧
      ∀ (γ : ∀ x, Path.Homotopic.Quotient base x) (N : ℕ → ℕ)
        (e : ∀ k, ThetaCircle.triangulation.Simplex k × Fin 3 ≃ Fin (N k))
        (h : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then 3 else 0)) ℂ
          ((ThetaCircle.triangulation.twistedChainComplex
            (Hyperbolic.adjointPSL.comp fourGroupHom) γ).homology k))
        (u : Fin 3 → Fin 12 → Fin 3 → ℂ) (ε : Fin 3 → ThetaCircle.triangulation.Simplex 2 → ℤ)
        (z₁ : Fin 3 → (ThetaCircle.triangulation.twistedChainComplex
          (Hyperbolic.adjointPSL.comp fourGroupHom) γ).cycles 1)
        (z₂ : Fin 3 → (ThetaCircle.triangulation.twistedChainComplex
          (Hyperbolic.adjointPSL.comp fourGroupHom) γ).cycles 2),
      (∀ i x, ThetaCircle.triangulation.vertex x ∈ surface i → u i x ≠ 0) →
      (∀ i x y, {x, y} ∈ ThetaCircle.triangulation.faces →
        ThetaCircle.triangulation.carrier {x, y} ⊆ surface i →
          ((Hyperbolic.adjointPSL (fourGroupHom (ThetaCircle.triangulation.edgeLoop γ x y)) :
            Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ u i x = u i y) →
      (∀ i, ThetaCircle.triangulation.IsTriangleSigning (surface i) (ε i)) →
      (∀ i,
        ((ThetaCircle.triangulation.twistedChainComplex
          (Hyperbolic.adjointPSL.comp fourGroupHom) γ).iCycles 1).hom (z₁ i) =
            ThetaCircle.triangulation.edgeLoopChain (circuit i) (u i) ∧
          ((ThetaCircle.triangulation.twistedChainComplex
            (Hyperbolic.adjointPSL.comp fourGroupHom) γ).homologyπ 1).hom (z₁ i) =
            h 1 (Fin.cast (by simp) i) ∧
        ((ThetaCircle.triangulation.twistedChainComplex
          (Hyperbolic.adjointPSL.comp fourGroupHom) γ).iCycles 2).hom (z₂ i) =
            (fun q => (ε i q.1 : ℂ) * u i (q.1.vertex 0) q.2) ∧
          ((ThetaCircle.triangulation.twistedChainComplex
            (Hyperbolic.adjointPSL.comp fourGroupHom) γ).homologyπ 2).hom (z₂ i) =
            h 2 (Fin.cast (by simp) i)) →
      Torsion.torsion (ThetaCircle.triangulation.twistedChainComplex
          (Hyperbolic.adjointPSL.comp fourGroupHom) γ)
        (ThetaCircle.triangulation.twistedBasis
          (Hyperbolic.adjointPSL.comp fourGroupHom) γ e) h = τ₀ ∨
      Torsion.torsion (ThetaCircle.triangulation.twistedChainComplex
          (Hyperbolic.adjointPSL.comp fourGroupHom) γ)
        (ThetaCircle.triangulation.twistedBasis
          (Hyperbolic.adjointPSL.comp fourGroupHom) γ e) h = -τ₀ := by
  classical
  let f := Hyperbolic.adjointPSL
  have hf := Hyperbolic.AdjointSanity.adjointPSL_halfTurn_false
  have hf' := Hyperbolic.AdjointSanity.adjointPSL_halfTurn_true
  obtain ⟨γ₀, N₀, e₀, h₀, u₀, c₀, ε₀, z₀, z₀', -, hu₀, hp₀, hc₀, hz₀⟩ :=
    exists_torsionData f hf hf'
  refine ⟨_, Torsion.torsion_ne_zero _
    (ThetaCircle.triangulation.twistedBasis (f.comp fourGroupHom) γ₀ e₀) h₀
    ThetaCircle.triangulation.numVertices fun k => eq_zero_of_numVertices_le _ e₀, ?_⟩
  intro γ N e h u ε z₁ z₂ hu hp hε hz
  obtain ⟨φ, hφ, hρ⟩ := exists_phases f hf hf' γ₀
  obtain ⟨φ', hφ', hρ'⟩ := exists_phases f hf hf' γ
  have hcar : ∀ i x y, {x, y} ∈ ThetaCircle.triangulation.faces → InSurface i {x, y} →
      ThetaCircle.triangulation.carrier {x, y} ⊆ surface i :=
    fun i x y hf hs => (carrier_subset_iff i hf).2 hs
  let U : Fin 3 → Fin 12 → Fin 3 → ℂ := fun i x =>
    (f (fourGroupHom (liftChange γ₀ γ (ThetaCircle.triangulation.vertex x))) :
      Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u i x
  have hU : ∀ i x y, {x, y} ∈ ThetaCircle.triangulation.complex.faces → InSurface i {x, y} →
      ((f.comp fourGroupHom) (ThetaCircle.triangulation.edgeLoop γ₀ x y) :
        Matrix (Fin 3) (Fin 3) ℂ) *ᵥ U i x = U i y := by
    intro i x y hxy hs
    have key := congrArg (fun g => (f (fourGroupHom g) : Matrix (Fin 3) (Fin 3) ℂ))
      (ThetaCircle.triangulation.liftChange_mul_edgeLoop γ₀ γ hxy)
    simp only [map_mul, Units.val_mul] at key
    show _ *ᵥ (_ *ᵥ u i x) = _ *ᵥ u i y
    rw [Matrix.mulVec_mulVec]
    exact (congrArg (· *ᵥ u i x) key.symm).trans
      ((Matrix.mulVec_mulVec _ _ _).symm.trans
        (congrArg _ (hp i x y hxy (hcar i x y hxy hs))))
  choose a ha using fun i => exists_eq_smul_parallelVector hφ hρ i (hU i)
  choose b hb using fun i => exists_eq_smul_parallelVector hφ hρ i
    (U := u₀ i) fun x y hxy hs => hp₀ i x y hxy (hcar i x y hxy hs)
  have hb0 : ∀ i, b i ≠ 0 := fun i h => hu₀ i 0
    ((vertex_mem_surface_iff i 0).2 (inSurface_zero i))
    (by rw [hb i 0 (inSurface_zero i), h, zero_smul])
  have hcycle : ∀ {ψ : Fin 12 → Fin 3 → ℂˣ} {γ' : ∀ x, Path.Homotopic.Quotient base x}
      (_ : ∀ v, ψ v * ψ v = 1)
      (_ : ∀ v w : Fin 12, {v, w} ∈ ThetaCircle.triangulation.complex.faces →
        ∃ s : Fin 3 → ℂˣ, ((f.comp fourGroupHom) (ThetaCircle.triangulation.edgeLoop γ' v w) :
          Matrix (Fin 3) (Fin 3) ℂ) = spectral s ∧
          ∀ c, (s c : ℂ) = ψ v c * ψ w c * Certificate.edgeSign c v w)
      (i : Fin 3) {w : Fin 12 → Fin 3 → ℂ} {η : ThetaCircle.triangulation.Simplex 2 → ℤ}
      (_ : ∀ x, ThetaCircle.triangulation.vertex x ∈ surface i → w x ≠ 0)
      (_ : ∀ x y, {x, y} ∈ ThetaCircle.triangulation.faces →
        ThetaCircle.triangulation.carrier {x, y} ⊆ surface i →
          ((f.comp fourGroupHom) (ThetaCircle.triangulation.edgeLoop γ' x y) :
            Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w x = w y)
      (_ : ThetaCircle.triangulation.IsTriangleSigning (surface i) η)
      (z : (ThetaCircle.triangulation.twistedChainComplex (f.comp fourGroupHom) γ').cycles 2)
      (_ : ((ThetaCircle.triangulation.twistedChainComplex
          (f.comp fourGroupHom) γ').iCycles 2).hom z =
        fun q => (η q.1 : ℂ) * w (q.1.vertex 0) q.2),
      ∃ κ : ℤˣ, ∀ j, η (triangleCell j) = κ * cycleSign i j := by
    intro ψ γ' hψ hρψ i w η hw hwp hη z hzη
    refine exists_sign_eq_cycleSign hψ hρψ i
      (hw 0 ((vertex_mem_surface_iff i 0).2 (inSurface_zero i)))
      (fun x y hxy hs => hwp x y hxy (hcar i x y hxy hs))
      (fun j => ⟨fun hj => (hη _).1 ((carrier_subset_iff i (triangleCell j).2.1).2 hj),
        fun hj => (hη _).2 fun hA => hj ((carrier_subset_iff i (triangleCell j).2.1).1 hA)⟩) ?_
    exact ((twisted_d _ γ' 1 _).symm.trans
      (congrArg _ hzη.symm)).trans (Torsion.d_iCycles_apply _ 2 1 z)
  choose κ₀ hκ₀ using fun i => hcycle hφ hρ i (hu₀ i) (hp₀ i) (hc₀ i).2.2 _ (hz₀ i).2.2.1
  choose κ hκ using fun i => hcycle hφ' hρ' i (hu i) (hp i) (hε i) _ (hz i).2.2.1
  exact torsion_eq_or_neg_of_choices _ e₀ e h₀ h u₀ u circuit ε₀ ε (fun i => a i / b i)
    (fun i => κ i * κ₀ i) (fun g => Hyperbolic.det_adjointPSL _)
    (fun i k => (carrier_subset_iff i (circuit_edge i k).1).2 (circuit_edge i k).2)
    (fun i => (hc₀ i).2.2)
    (fun i x hx => by
      have hx' := (vertex_mem_surface_iff i x).1 hx
      refine (ha i x hx').trans ?_
      rw [hb i x hx', smul_smul, div_mul_cancel₀ _ (hb0 i)])
    (fun i q => by
      obtain ⟨j, rfl⟩ := bijective_triangleCell.2 q
      rw [hκ, hκ₀, Units.val_mul, ← mul_assoc, mul_assoc (κ i : ℤ), ← Units.val_mul,
        Int.units_mul_self, Units.val_one, mul_one])
    z₀ z₀' z₁ z₂ hz₀ hz

open FundamentalShadowLink.OneBlock in
/-- **The source's kind of example**: the exterior of a fundamental shadow link, a hyperbolic link
exterior, with the holonomy of its complete structure of finite volume and a curve through both
octahedra on each of its three tori, has the torsions `32 i` and `-32 i`, and no other from any
triangulation, paths, bases and parallel vectors.  This is the value `±2 ^ 3 √(det G)` of Wong and
Yang, where the Gram matrix `G` of the octahedron has `1` on the diagonal and `-1` elsewhere. -/
theorem exists_hyperbolicExterior :
    ∃ (S : Hyperbolic.CompleteStructure ↥(⋃ h, triangulation.cuspTorus h)ᶜ)
      (x₀ : ↥(⋃ h, triangulation.cuspTorus h)ᶜ)
      (ρ : FundamentalGroup _ x₀.1 →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      (μ : Fin 3 → C(Circle, _)),
      S.volume < ⊤ ∧
      S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) ∧
      (∀ k, (cuspCurve k).Represents (μ k)) ∧
      ∀ τ, IsAdjointTorsion ρ (fun k => triangulation.cuspTorus (cuspEquiv.symm k)) μ τ ↔
        τ = 32 * Complex.I ∨ τ = -(32 * Complex.I) := by
  obtain ⟨-, S, x₀, ρ, hvol, hol, hdev⟩ :=
    FurtherTheory.exists_developingHolonomy_of_isOctahedralSplitting
      FundamentalShadowLink.OctahedralSanity.example_oneBlock
  choose μ hμ using fun k =>
    TuraevViro.GluedTetrahedra.ShapeHolonomySanity.exists_represents (cuspCurve k)
  have hμT : ∀ k θ, μ k θ ∈ triangulation.cuspTorus (cuspEquiv.symm k) := fun k θ => by
    rw [show cuspEquiv.symm k = triangulation.cuspAt ((cuspCurve k).step 0).1
      (((cuspCurve k).step 0).2 0) from cuspEquiv.injective (by
        rw [cuspEquiv_cuspCurve, Equiv.apply_symm_apply])]
    exact TuraevViro.GluedTetrahedra.ShapeHolonomySanity.mem_cuspTorus_of_represents _ (hμ k) θ
  obtain ⟨⟨τ₀, h₀⟩, h⟩ := FurtherTheory.OneBlock.exists_isAdjointTorsion
    FundamentalShadowLink.OctahedralSanity.example_oneBlock hdev μ hμ hμT
  refine ⟨S, x₀, ρ, μ, hvol, hol, hμ, fun τ => ⟨h τ, ?_⟩⟩
  rcases h τ₀ h₀ with rfl | rfl
  · rintro (rfl | rfl)
    exacts [h₀, isAdjointTorsion_neg h₀]
  · rintro (rfl | rfl)
    exacts [neg_neg (32 * Complex.I) ▸ isAdjointTorsion_neg h₀, h₀]

end TriangulationB.AdjointSanity

end
