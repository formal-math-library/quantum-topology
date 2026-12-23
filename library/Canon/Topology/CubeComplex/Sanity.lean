/-
Tests for cube complexes.
-/
import Canon.Topology.CubeComplex
import Canon.Lemmas.Topology.CubeComplex.Examples
import Canon.Lemmas.Topology.CubeComplex.Edge
import Canon.Lemmas.Topology.CubeComplex.Salvetti
import Canon.Lemmas.Topology.CubeComplex.Separation
import Canon.Lemmas.FurtherTheory.CubeComplex.CellComplex
import Canon.Lemmas.FurtherTheory.CubeComplex.Gluing
import Canon.Lemmas.FurtherTheory.CubeComplex.Link
import Canon.Lemmas.FurtherTheory.CubeComplex.Salvetti
import Canon.Lemmas.FurtherTheory.CubeComplex.StandardCube
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests for cube complexes and isometries of cubes

* The isometries of the cube preserve the Euclidean distance, are bijective, are determined by
  their action, are closed under composition, are all the isometries of the cube in every
  dimension, and number `2ⁿ n!`.
* The characteristic map of a cube is injective on the open cube; the ends of an edge are
  vertices; the boundary of a cube lies in open cubes of lower dimension; a map out of a complex
  is continuous when it is on every cube; the dimensions of the cubes that cover it are bounded;
  every vertex, edge and square of a table gives such a complex.
* A complex is the quotient of the disjoint union of its cubes by the isometric identifications
  of faces, and the spaces with such a structure are exactly the Hausdorff finite-dimensional CW
  complexes whose cells are cubes with combinatorial attaching maps.
* Links: each side at a corner is one end at that vertex, every set of ends at a corner gives one
  simplex, faces of simplices are simplices, and in a regular complex a simplex is determined by
  its vertices. Nonpositive curvature says that the links are flag simplicial complexes, which
  gives the cube complexes of the standing assumption of Aschenbrenner, Friedl and Wilton.
* Examples: the cube `[0,1]ᴺ` with its faces; the Möbius band of one square, which glues a side
  backwards; the circle, made of one vertex and one edge; the
  torus `(ℝ/ℤ)ᵏ` with one vertex and a `k`-cube in every dimension `k`; the Salvetti complex of
  every finite graph, with a cube for each clique, squares that read `uvu⁻¹v⁻¹`, and `π₁`
  isomorphic to `G.RightAngledArtinGroup`; complexes with finitely many cubes
  are compact.
* Non-examples of nonpositive curvature: a folded square and the boundary of the 3-cube.
* Non-example: a totally disconnected space that is not discrete, such as the rational numbers.
-/

namespace CubeComplex.Sanity

open SquareTable SquareTable.Example FurtherTheory.CubeComplexes

/-- The point of `ℝⁿ` of a point of the cube. -/
def toEuclidean {n : ℕ} (x : Cube n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (x i : ℝ)

/-- An isometry of the cube preserves the Euclidean distance. -/
theorem dist_apply {n : ℕ} (τ : CubeIsometry n) (x y : Cube n) :
    dist (toEuclidean (τ.apply x)) (toEuclidean (τ.apply y)) =
      dist (toEuclidean x) (toEuclidean y) := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp τ.perm fun i => dist ((x i : ℝ)) (y i : ℝ) ^ 2)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [toEuclidean, CubeIsometry.apply, Real.dist_eq]
  cases τ.flip i <;> simp [unitInterval.coe_symm_eq, abs_sub_comm]

/-- An isometry of the cube is bijective. -/
theorem bijective_apply {n : ℕ} (τ : CubeIsometry n) : Function.Bijective τ.apply := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun y j =>
    if τ.flip (τ.perm.symm j) then unitInterval.symm (y (τ.perm.symm j)) else y (τ.perm.symm j),
    fun x => funext fun j => ?_, fun y => funext fun i => ?_⟩
  · cases h : τ.flip (τ.perm.symm j) <;> simp [CubeIsometry.apply, h]
  · cases h : τ.flip i <;> simp [CubeIsometry.apply, h]

/-- An isometry of the cube is determined by its action. -/
theorem apply_injective {n : ℕ} :
    Function.Injective (CubeIsometry.apply : CubeIsometry n → Cube n → Cube n) := by
  intro τ τ' h
  have h0 := congrFun h fun _ => 0
  have hflip : τ.flip = τ'.flip := funext fun i => by
    have hi := congrFun h0 i
    cases ha : τ.flip i <;> cases hb : τ'.flip i <;> simp_all [CubeIsometry.apply]
  refine CubeIsometry.ext (Equiv.ext fun i => ?_) hflip
  by_contra hne
  have hi := congrFun (congrFun h fun j => if j = τ.perm i then 1 else 0) i
  cases ha : τ.flip i <;>
    simp [CubeIsometry.apply, ← hflip, ha, Ne.symm hne] at hi

/-- In dimension 1 every isometry of the interval is an isometry of the cube. -/
theorem exists_eq_apply_one (f : unitInterval → unitInterval) (hf : Isometry f) :
    ∃ τ : CubeIsometry 1, ∀ t, f t = τ.apply (fun _ => t) 0 := by
  have h : ∀ s t, |((f s : ℝ)) - f t| = |(s : ℝ) - t| := fun s t => hf.dist_eq s t
  have h01 := h 0 1
  rcases abs_cases ((f 0 : ℝ) - f 1) with hc | hc
  · refine ⟨⟨1, fun _ => true⟩, fun t => Subtype.ext ?_⟩
    have h0 := h 0 t
    have hb := (f 0).2.2
    have hb' := (f 1).2.1
    have ht := (f t).2.2
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_sub, abs_neg, abs_one,
      abs_of_nonneg t.2.1] at h01 h0
    simp [CubeIsometry.apply, unitInterval.coe_symm_eq]
    rcases abs_cases ((f 0 : ℝ) - f t) with h' | h' <;> linarith
  · refine ⟨⟨1, fun _ => false⟩, fun t => Subtype.ext ?_⟩
    have h0 := h 0 t
    have hb := (f 1).2.2
    have hb' := (f 0).2.1
    have ht := (f t).2.1
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_sub, abs_neg, abs_one,
      abs_of_nonneg t.2.1] at h01 h0
    simp [CubeIsometry.apply]
    rcases abs_cases ((f 0 : ℝ) - f t) with h' | h' <;> linarith

/-- The isometries of the cube are closed under composition. -/
theorem exists_apply_comp {n : ℕ} (σ τ : CubeIsometry n) :
    ∃ ρ : CubeIsometry n, ρ.apply = σ.apply ∘ τ.apply := by
  refine ⟨⟨σ.perm.trans τ.perm, fun i => xor (σ.flip i) (τ.flip (σ.perm i))⟩,
    funext fun x => funext fun i => ?_⟩
  simp only [CubeIsometry.apply, Function.comp_apply, Equiv.trans_apply]
  rcases Bool.eq_false_or_eq_true (σ.flip i) with h | h <;>
    rcases Bool.eq_false_or_eq_true (τ.flip (σ.perm i)) with h' | h' <;> simp [h, h']

/-- The cube `[0,1]ⁿ` has `2ⁿ n!` isometries. -/
theorem card_cubeIsometry (n : ℕ) : Nat.card (CubeIsometry n) = 2 ^ n * n.factorial := by
  rw [Nat.card_congr (⟨fun σ => (σ.perm, σ.flip), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩ :
    CubeIsometry n ≃ Equiv.Perm (Fin n) × (Fin n → Bool)), Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_perm, Nat.card_fun]
  simp [mul_comm]

/-- The square of the Euclidean distance of two points of the cube. -/
theorem dist_sq_toEuclidean {n : ℕ} (x y : Cube n) :
    dist (toEuclidean x) (toEuclidean y) ^ 2 = ∑ i, ((x i : ℝ) - y i) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [toEuclidean, Real.dist_eq, sq_abs]

/-- In every dimension every isometry of the cube is a permutation of coordinates followed by
reflections: it sends corners to corners, opposite corners being the points at maximal distance. -/
theorem exists_eq_apply {n : ℕ} (f : Cube n → Cube n)
    (hf : ∀ x y, dist (toEuclidean (f x)) (toEuclidean (f y)) =
      dist (toEuclidean x) (toEuclidean y)) :
    ∃ τ : CubeIsometry n, f = τ.apply := by
  classical
  let D : Cube n → Cube n → ℝ := fun x y => ∑ i, ((x i : ℝ) - y i) ^ 2
  have hD : ∀ x y, D (f x) (f y) = D x y := fun x y => by
    simp only [D, ← dist_sq_toEuclidean, hf]
  have hcorner : ∀ c : Fin n → Bool, ∃ d : Fin n → Bool, f (corner c) = corner d := by
    intro c
    have hmax : D (f (corner c)) (f (corner fun i => !c i)) = n := by
      rw [hD]
      have h1 : ∀ i, (((corner c) i : ℝ) - (corner (fun i => !c i)) i) ^ 2 = 1 := fun i => by
        cases h : c i <;> simp [corner, endPoint, h]
      simp [D, h1]
    have hle : ∀ i, (((f (corner c)) i : ℝ) - (f (corner fun i => !c i)) i) ^ 2 ≤ 1 := fun i => by
      nlinarith [(f (corner c) i).2.1, (f (corner c) i).2.2, (f (corner fun i => !c i) i).2.1,
        (f (corner fun i => !c i) i).2.2]
    have heq : ∀ i, (((f (corner c)) i : ℝ) - (f (corner fun i => !c i)) i) ^ 2 = 1 := fun i =>
      (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 (hmax.trans (by simp)) i (Finset.mem_univ i)
    refine ⟨fun i => decide (f (corner c) i = 1), funext fun i => ?_⟩
    by_cases h1 : f (corner c) i = 1
    · simp [corner, endPoint, h1]
    · have h1' : ((f (corner c) i : ℝ)) ≠ 1 := fun h => h1 (Subtype.ext h)
      have : ((f (corner c) i : ℝ)) = 0 := by
        rcases sq_eq_one_iff.1 (heq i) with h | h
        · exact absurd (le_antisymm (f (corner c) i).2.2
            (by linarith [(f (corner fun i => !c i) i).2.1])) h1'
        · linarith [(f (corner c) i).2.1, (f (corner fun i => !c i) i).2.2]
      simp [corner, endPoint, h1, Subtype.ext_iff, this]
  choose g hg using hcorner
  let o : Fin n → Bool := fun _ => false
  let u : Fin n → Fin n → Bool := fun j i => decide (i = j)
  have hnum : ∀ c d : Fin n → Bool,
      D (corner c) (corner d) = (Finset.univ.filter fun i => c i ≠ d i).card := by
    intro c d
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : c i <;> cases h' : d i <;> simp [corner, endPoint, h, h']
  have hone : ∀ j, (Finset.univ.filter fun i => g (u j) i ≠ g o i).card = 1 := fun j => by
    have h := hD (corner (u j)) (corner o)
    rw [hg, hg, hnum, hnum] at h
    rw [Nat.cast_inj.1 h]
    refine Finset.card_eq_one.2 ⟨j, ?_⟩
    ext i
    simp [u, o]
  choose π hπ using fun j => Finset.card_eq_one.1 (hone j)
  have hπ' : ∀ j i, g (u j) i = if i = π j then !g o i else g o i := fun j i => by
    have := Finset.ext_iff.1 (hπ j) i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
    by_cases h : i = π j
    · rw [if_pos h]
      cases ha : g (u j) i <;> cases hb : g o i <;> simp_all
    · rw [if_neg h]
      exact not_not.1 (mt this.1 h)
  -- the coordinate `π j` of the image reads off the coordinate `j`
  have hread : ∀ x j, ((f x) (π j) : ℝ) = if g o (π j) then 1 - (x j : ℝ) else x j := by
    intro x j
    have h0 := hD x (corner o)
    have h1 := hD x (corner (u j))
    rw [hg] at h0 h1
    have e : ∀ y : Cube n, ∀ c c' : Fin n → Bool, ∀ m, (∀ i, i ≠ m → c i = c' i) →
        D y (corner c) - D y (corner c') =
          ((y m : ℝ) - (corner c) m) ^ 2 - ((y m : ℝ) - (corner c') m) ^ 2 := by
      intro y c c' m hm
      simp only [D, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single_of_mem m (Finset.mem_univ m) fun i _ hi => ?_
      simp [corner, hm i hi]
    have ex := e x (u j) o j fun i hi => by simp [u, o, hi]
    have ey := e (f x) (g (u j)) (g o) (π j) fun i hi => by simp [hπ', hi]
    rw [← h0, ← h1] at ex
    rw [ex] at ey
    cases h : g o (π j) <;>
      simp [corner, endPoint, hπ', h, u, o] at ey ⊢ <;> nlinarith
  have hinj : Function.Injective π := fun j k h => by
    by_contra hne
    have h1 := hread (corner (u j)) j
    have h2 := hread (corner (u j)) k
    rw [← h] at h2
    rw [h1] at h2
    cases hb : g o (π j) <;> simp [corner, endPoint, u, hb, Ne.symm hne] at h2
  let π' : Equiv.Perm (Fin n) := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj)
  refine ⟨⟨π'.symm, g o⟩, funext fun x => funext fun i => ?_⟩
  obtain ⟨j, rfl⟩ := π'.surjective i
  refine Subtype.ext ?_
  have := hread x j
  change ((f x) (π j) : ℝ) = ((CubeIsometry.apply ⟨π'.symm, g o⟩ x) (π' j) : ℝ)
  rw [this]
  have e2 : π' j = π j := rfl
  have e3 : π'.symm (π j) = j := e2 ▸ π'.symm_apply_apply j
  cases h : g o (π j) <;>
    simp [CubeIsometry.apply, e2, h, e3, unitInterval.coe_symm_eq]

/-- Every cube has interior points, for instance its centre. -/
theorem exists_isInterior (n : ℕ) : ∃ x : Cube n, IsInterior x :=
  ⟨fun _ => ⟨1 / 2, by norm_num, by norm_num⟩, fun _ => by constructor <;> norm_num⟩

/-- The characteristic map of a cube is injective on the open cube. -/
theorem injOn_interior {X : Type} [TopologicalSpace X] (K : CubeComplex X) {n : ℕ}
    (e : K.cell n) : Set.InjOn (K.map e) {x | IsInterior x} := by
  intro x hx y hy h
  obtain ⟨p, -, hp⟩ := K.existsUnique_interior (K.map e y)
  have h1 := (hp ⟨n, e, x⟩ ⟨hx, h⟩).trans (hp ⟨n, e, y⟩ ⟨hy, rfl⟩).symm
  simpa using h1

/-- Both ends of an edge are vertices. -/
theorem exists_vertex_eq {X : Type} [TopologicalSpace X] (K : CubeComplex X) (a : K.End) :
    ∃ v : K.cell 0, ∀ x, K.map v x = End.origin a := by
  obtain ⟨v, τ, h⟩ := K.exists_face a.1 0 a.2
  refine ⟨v, fun x => ?_⟩
  have := h x
  rw [Subsingleton.elim (τ.apply x) x] at this
  rw [← this]
  unfold End.origin
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp [faceInclusion]

/-- A complex with finitely many cubes is compact. -/
theorem compactSpace_of_finite {X : Type} [TopologicalSpace X] (K : CubeComplex X)
    [Finite (Σ n, K.cell n)] : CompactSpace X := by
  refine ⟨?_⟩
  have hcover : (⋃ p : Σ n, K.cell n, Set.range (K.map p.2)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨p, hp, -⟩ := K.existsUnique_interior x
    exact Set.mem_iUnion.2 ⟨⟨p.1, p.2.1⟩, p.2.2, hp.2⟩
  rw [← hcover]
  exact isCompact_iUnion fun p => isCompact_range (K.map p.2).continuous

/-- A totally disconnected space that has a cube complex structure is discrete. -/
theorem discreteTopology_of_totallyDisconnected {X : Type} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] (K : CubeComplex X) : DiscreteTopology X := by
  refine discreteTopology_iff_forall_isClosed.2 fun s => K.isClosed_of_preimage s fun n e => ?_
  have hc : ∀ x y, K.map e x = K.map e y := fun x y =>
    (isPreconnected_range (K.map e).continuous).subsingleton ⟨x, rfl⟩ ⟨y, rfl⟩
  by_cases h : K.map e 0 ∈ s
  · have : K.map e ⁻¹' s = Set.univ := Set.eq_univ_of_forall fun x => by
      rw [Set.mem_preimage, hc x 0]
      exact h
    rw [this]
    exact isClosed_univ
  · have : K.map e ⁻¹' s = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h (hc x 0 ▸ hx)
    rw [this]
    exact isClosed_empty

/-- The rational numbers have no cube complex structure. -/
theorem isEmpty_rat : IsEmpty (CubeComplex ℚ) := ⟨fun K => by
  have h := discreteTopology_of_totallyDisconnected K
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_discrete ({0} : Set ℚ)) 0 rfl
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hq : q ∈ Metric.ball (0 : ℚ) ε := by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos hq0]
    exact hqε
  exact hq0.ne' (by rw [Set.mem_singleton_iff.1 (hball hq), Rat.cast_zero])⟩

/-- The complex of one vertex and one edge is homeomorphic to the circle `ℝ/ℤ`. -/
theorem nonempty_homeomorph_circle : Nonempty (loop.Space ≃ₜ AddCircle (1 : ℝ)) := by
  have := Fact.mk (zero_lt_one' ℝ)
  let g : loop.Total → AddCircle (1 : ℝ) := fun p =>
    match p with
    | ⟨⟨1, _⟩, x⟩ => ((x 0 : ℝ) : AddCircle (1 : ℝ))
    | _ => 0
  have hg : Continuous g := by
    refine continuous_sigma fun p => ?_
    rcases p with ⟨_ | _ | _ | n, e⟩
    · exact continuous_const
    · exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp (continuous_apply 0))
    · exact (e : Fin 0).elim0
    · exact (e : Empty).elim
  let v : loop.Position → AddCircle (1 : ℝ) := fun p =>
    match p with
    | Sum.inr (Sum.inl (_, t)) => ((t : ℝ) : AddCircle (1 : ℝ))
    | _ => 0
  have hv : ∀ p : loop.Total, v (loop.position p.1.1 p.1.2 p.2) = g p := by
    rintro ⟨⟨_ | _ | _ | n, e⟩, x⟩
    · rfl
    · change v (loop.edgePosition e (x 0)) = ((x 0 : ℝ) : AddCircle (1 : ℝ))
      by_cases h0 : x 0 = 0
      · simp [edgePosition, h0, v]
      by_cases h1 : x 0 = 1
      · simp [edgePosition, h1, v, AddCircle.coe_period]
      simp [edgePosition, h0, h1, v]
    · exact (e : Fin 0).elim0
    · exact (e : Empty).elim
  let f : loop.Space → AddCircle (1 : ℝ) := Quotient.lift g fun p q h => by
    rw [← hv, ← hv]
    exact congrArg v h
  have hf : Continuous f := continuous_quot_lift _ hg
  have hinj : ∀ a b : loop.Total, g a = g b → loop.position a.1.1 a.1.2 a.2 =
      loop.position b.1.1 b.1.2 b.2 := by
    have hpos : ∀ p : loop.Total, loop.position p.1.1 p.1.2 p.2 =
        if g p = 0 then Sum.inl 0 else Sum.inr (Sum.inl (0,
          Set.projIcc 0 1 zero_le_one (AddCircle.equivIco 1 0 (g p) : ℝ))) := by
      rintro ⟨⟨_ | _ | _ | n, e⟩, x⟩
      · have he : e = (0 : Fin 1) := Fin.fin_one_eq_zero e
        subst he
        simp [g, SquareTable.position]
      · change loop.edgePosition e (x 0) = _
        have hco : g ⟨⟨1, e⟩, x⟩ = ((x 0 : ℝ) : AddCircle (1 : ℝ)) := rfl
        rw [hco]
        by_cases h0 : x 0 = 0
        · simp [edgePosition, h0]
        by_cases h1 : x 0 = 1
        · simp [edgePosition, h1, AddCircle.coe_period]
        have hlt : (x 0 : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1
        have hgt : (0 : ℝ) < x 0 := unitInterval.pos_iff_ne_zero.2 h0
        have hm : (x 0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hgt.le, by simpa using hlt⟩
        have hne : ((x 0 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := fun hz => by
          rw [← QuotientAddGroup.mk_zero,
            AddCircle.coe_eq_coe_iff_of_mem_Ico hm ⟨le_rfl, by norm_num⟩] at hz
          exact hgt.ne' hz
        rw [if_neg hne, AddCircle.equivIco_coe_eq hm, Set.projIcc_val]
        simp [edgePosition, h0, h1, Fin.fin_one_eq_zero e]
      · exact (e : Fin 0).elim0
      · exact (e : Empty).elim
    intro a b h
    rw [hpos a, hpos b, h]
  have : Finite (Σ n, loop.complex.cell n) := by
    refine Finite.of_injective
      (fun p : Σ n, loop.Cell n => (if p.1 = 0 then (0 : Fin 2) else 1)) ?_
    rintro ⟨_ | _ | _ | n, e⟩ ⟨_ | _ | _ | m, e'⟩ h <;>
      first
        | exact (e : Fin 0).elim0 | exact (e' : Fin 0).elim0
        | exact (e : Empty).elim | exact (e' : Empty).elim
        | exact absurd h Fin.zero_ne_one
        | exact absurd h.symm Fin.zero_ne_one
        | exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := Fin 1) e e'))
  have := compactSpace_of_finite loop.complex
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨?_, ?_⟩) hf⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b => exact fun h => Quotient.sound (hinj a b h)
  · intro y
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨Quotient.mk _ ⟨⟨1, (0 : Fin 1)⟩, fun _ => ⟨Int.fract t, Int.fract_nonneg t,
      (Int.fract_lt_one t).le⟩⟩, ?_⟩
    change ((Int.fract t : ℝ) : AddCircle (1 : ℝ)) = _
    refine (QuotientAddGroup.eq).2 ?_
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨⌊t⌋, by rw [Int.fract, zsmul_eq_mul, mul_one]; ring⟩

/-- A point on the boundary of a cube is an interior point of a cube of lower dimension. -/
theorem exists_lower_of_not_isInterior {X : Type} [TopologicalSpace X] (K : CubeComplex X)
    {n : ℕ} (e : K.cell n) {x : Cube n} (hx : ¬IsInterior x) :
    ∃ m, m < n ∧ ∃ (f : K.cell m) (y : Cube m), IsInterior y ∧ K.map f y = K.map e x := by
  induction n with
  | zero => exact absurd (fun i => i.elim0) hx
  | succ n ih =>
    obtain ⟨i, b, hb⟩ : ∃ i b, x i = endPoint b := by
      by_contra h
      push Not at h
      exact hx fun i => ⟨unitInterval.pos_iff_ne_zero.2 (h i false),
        unitInterval.lt_one_iff_ne_one.2 (h i true)⟩
    have he : x = faceInclusion i b (fun k => x (i.succAbove k)) := by
      rw [faceInclusion, ← hb]
      exact (Fin.insertNth_self_removeNth i x).symm
    obtain ⟨f, τ, hf⟩ := K.exists_face e i b
    rw [he, hf]
    set y : Cube n := τ.apply fun k => x (i.succAbove k)
    by_cases hy : IsInterior y
    · exact ⟨n, n.lt_succ_self, f, y, hy, rfl⟩
    · obtain ⟨m, hm, g, z, hz, hgz⟩ := ih f hy
      exact ⟨m, hm.trans n.lt_succ_self, g, z, hz, hgz⟩

/-- A map out of a cube complex is continuous as soon as it is continuous on every cube. -/
theorem continuous_of_continuous_map {X : Type} [TopologicalSpace X] (K : CubeComplex X)
    {Y : Type} [TopologicalSpace Y] {f : X → Y}
    (hf : ∀ (n : ℕ) (e : K.cell n), Continuous (f ∘ K.map e)) : Continuous f :=
  continuous_iff_isClosed.2 fun _ hs => K.isClosed_of_preimage _ fun n e => hs.preimage (hf n e)

/-- A cube complex is covered by cubes of bounded dimension. -/
theorem exists_dimension_le {X : Type} [TopologicalSpace X] (K : CubeComplex X) :
    ∃ N, ∀ x, ∃ (n : ℕ) (e : K.cell n) (y : Cube n), n ≤ N ∧ IsInterior y ∧ K.map e y = x := by
  obtain ⟨N, hN⟩ := K.finiteDimensional
  refine ⟨N, fun x => ?_⟩
  obtain ⟨⟨n, e, y⟩, ⟨hy, hx⟩, -⟩ := K.existsUnique_interior x
  exact ⟨n, e, y, not_lt.1 fun h => (hN n h).false e, hy, hx⟩

/-- In the circle of one vertex and one edge both ends of the edge are glued to one point. -/
theorem exists_loop : ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X) (e : K.cell 1),
    K.map e (fun _ => 0) = K.map e fun _ => 1 :=
  ⟨loop.Space, inferInstance, loop.complex, (0 : Fin 1), by
    refine (loop.cubeMap_eq_iff (n := 1) (m := 1) (0 : Fin 1) (0 : Fin 1) _ _).2 ?_
    simp [SquareTable.position, edgePosition]⟩

/-- The torus `(ℝ/ℤ)ᵏ`, in every dimension, has a complex with one vertex and a `k`-cube. -/
theorem exists_torus (k : ℕ) : ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X),
    Nonempty (X ≃ₜ (Fin k → UnitAddCircle)) ∧ Subsingleton (K.cell 0) ∧ Nonempty (K.cell k) := by
  have hc : ∀ s : Set (Fin k), (⊤ : SimpleGraph (Fin k)).IsClique s := fun s a _ b _ hab => hab
  refine ⟨Salvetti.Space (⊤ : SimpleGraph (Fin k)), inferInstance, Salvetti.complex _,
    ⟨⟨⟨Subtype.val, fun x => ⟨x, hc _⟩, fun _ => rfl, fun _ => rfl⟩, continuous_subtype_val,
      continuous_id.subtype_mk _⟩⟩, ⟨fun a b => Subtype.ext ?_⟩,
    ⟨⟨OrderEmbedding.ofStrictMono id strictMono_id, hc _⟩⟩⟩
  ext i
  exact i.elim0

/-- The space of a cube complex is Hausdorff, as that of a cell complex. -/
theorem t2Space_of_cubeComplex {X : Type} [TopologicalSpace X] (K : CubeComplex X) : T2Space X :=
  K.t2Space

/-- The Salvetti complex of a finite graph `G` with vertices `Fin k`: one vertex, one edge for
each vertex of `G`, one `n`-cube for each clique of `n` vertices, for an edge `{u, v}` of `G` a
square whose two opposite pairs of sides are the loops of `u` and of `v`, nonpositive curvature,
and `π₁` isomorphic to `G.RightAngledArtinGroup`. -/
theorem exists_isNonpositivelyCurved_salvetti {k : ℕ} (G : SimpleGraph (Fin k)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X) (x : X),
      K.IsNonpositivelyCurved ∧ Subsingleton (K.cell 0) ∧ Nat.card (K.cell 1) = k ∧
      (∀ n, Nat.card (K.cell n) = Nat.card {s : Finset (Fin k) // G.IsNClique n s}) ∧
      (∃ edge : Fin k → K.cell 1, Function.Bijective edge ∧ ∀ u v, G.Adj u v →
        ∃ (q : K.cell 2) (i j : Fin 2), i ≠ j ∧ ∀ (b : Bool) (t : unitInterval),
          K.map q (Function.update (corner fun _ => b) i t) = K.map (edge u) (fun _ => t) ∧
            K.map q (Function.update (corner fun _ => b) j t) = K.map (edge v) (fun _ => t)) ∧
      Nonempty (FundamentalGroup X x ≃* G.RightAngledArtinGroup) := by
  have hcard : Nat.card ((Salvetti.complex G).cell 1) = k := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos 1) ?_
    have h := Nat.card_eq_of_bijective _ (Salvetti.endOf_bijective (G := G))
    simp only [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool] at h
    exact h.symm
  refine ⟨Salvetti.Space G, inferInstance, Salvetti.complex G, basePoint G,
    Salvetti.isNonpositivelyCurved G, ⟨fun a b => Subtype.ext ?_⟩, hcard,
    fun n => Nat.card_congr (cellEquivClique n),
    ⟨fun v => (Salvetti.endOf (G := G) v false).1, ⟨fun u v h => ?_, fun e => ?_⟩,
      fun u v h => exists_square_boundary G h⟩, nonempty_fundamentalGroup_mulEquiv G⟩
  · ext i
    exact i.elim0
  · exact congrArg (fun e : (Salvetti.complex G).cell 1 => Salvetti.direction (G := G) (e, false)) h
  · exact ⟨_, congrArg Prod.fst (Salvetti.endOf_direction (G := G) (e, false))⟩

/-- Nonpositive curvature is a further condition: a square with two adjacent sides folded
together is a cube complex without it. -/
theorem exists_not_isNonpositivelyCurved :
    ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X), ¬K.IsNonpositivelyCurved :=
  ⟨folded.Space, inferInstance, folded.complex, fun h =>
    absurd (h.1 2 (0 : Fin 1) (fun _ => false) 0 1 ((0, false) : Fin 3 × Bool)
      ((folded.isEdgeAt_square _ _ _ _).2 (by decide +kernel))
      ((folded.isEdgeAt_square _ _ _ _).2 (by decide +kernel))) (show (0 : Fin 2) ≠ 1 by decide)⟩

/-! ### The links of vertices -/

/-- Every side at every corner of a cube is the edge of exactly one end. -/
theorem existsUnique_isEdgeAt {X : Type} [TopologicalSpace X] (K : CubeComplex X) {n : ℕ}
    (e : K.cell n) (c : Fin n → Bool) (i : Fin n) : ∃! a : K.End, K.IsEdgeAt e c i a :=
  ⟨K.side e c i, K.isEdgeAt_side e c i, fun _ h => h.eq_side⟩

/-- The end of a side at a corner starts at the image of the corner. -/
theorem origin_of_isEdgeAt {X : Type} [TopologicalSpace X] (K : CubeComplex X) {n : ℕ}
    (e : K.cell n) (c : Fin n → Bool) (i : Fin n) (a : K.End) (h : K.IsEdgeAt e c i a) :
    a.origin = K.map e (corner c) :=
  origin_of_mem_endsAt K ⟨i, h⟩

/-- Reversing an oriented edge gives the same edge started at its other end: twice reversed it is
itself, it is a different end, and it starts at the image of the other end point. -/
theorem reverse_spec {X : Type} [TopologicalSpace X] (K : CubeComplex X) (a : K.End) :
    a.reverse.reverse = a ∧ a.reverse.1 = a.1 ∧ a.reverse ≠ a ∧
      a.reverse.origin = K.map a.1 fun _ => if a.2 then 0 else 1 := by
  obtain ⟨e, b⟩ := a
  cases b <;> simp [End.reverse, End.origin, endPoint]

/-- An edge gives one point to the link of each of its end points: the end there. -/
theorem endsAt_edge {X : Type} [TopologicalSpace X] (K : CubeComplex X) (a : K.End) :
    K.endsAt a.1 (fun _ => a.2) = {a} :=
  endsAt_one K a

/-- The points of the link of a vertex that a corner of a cube gives: the end `a` is one of them
exactly when the point a third of the way along some side from the corner is the point a third of
the way along the edge of `a` from the end `a`. -/
theorem mem_endsAt_iff_third {X : Type} [TopologicalSpace X] (K : CubeComplex X) {n : ℕ}
    (e : K.cell n) (c : Fin n → Bool) (a : K.cell 1 × Bool) (p q : unitInterval)
    (hp : (p : ℝ) = 1 / 3) (hq : (q : ℝ) = 2 / 3) :
    a ∈ K.endsAt e c ↔ ∃ i, K.map e (fun j => if j = i then (if c i then q else p) else
      endPoint (c j)) = K.map a.1 fun _ => if a.2 then q else p := by
  have hsymm : unitInterval.symm p = q := Subtype.ext (by
    rw [unitInterval.coe_symm_eq, hp, hq]
    norm_num)
  have hu : ∀ i, (fun j => if j = i then (if c i then q else p) else endPoint (c j)) =
      Function.update (corner c) i (if c i then unitInterval.symm p else p) := fun i => by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hsymm]
    · simp [hj, corner]
  refine ⟨fun ⟨i, hi⟩ => ⟨i, by rw [hu, hi p, hsymm]⟩, fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩
  rw [hu] at hi
  have hs := (K.isEdgeAt_side e c i p).symm.trans hi
  rw [hsymm] at hs
  have hint : ∀ b : Bool, IsInterior (n := 1) fun _ => if b then q else p := fun b _ => by
    cases b <;> simp [hp, hq] <;> norm_num
  have he := K.eq_of_interior_eq (hint _) (hint a.2) hs
  simp only [Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq] at he
  have hb : (K.side e c i).2 = a.2 := by
    have hv := congrArg Subtype.val (congrFun he.2 0)
    cases h₁ : (K.side e c i).2 <;> cases h₂ : a.2 <;> simp [h₁, h₂, hp, hq] at hv ⊢ <;>
      norm_num at hv
  rw [show a = K.side e c i from Prod.ext he.1.symm hb.symm]
  exact K.isEdgeAt_side e c i

/-- Faces of simplices of a link are simplices: some of the ends at a corner are all the ends at
a corner, at the same vertex, of a cube of as many dimensions as there are of them. -/
theorem exists_corner_of_subset {X : Type} [TopologicalSpace X] (K : CubeComplex X) {n : ℕ}
    (e : K.cell n) (c : Fin n → Bool) (t : Finset K.End)
    (ht : (t : Set K.End) ⊆ K.endsAt e c) :
    ∃ (e' : K.cell t.card) (c' : Fin t.card → Bool),
      K.map e' (corner c') = K.map e (corner c) ∧ K.endsAt e' c' = t :=
  exists_endsAt_eq_of_subset K e c ht

/-- The link of a vertex has the structure of a simplicial complex on the ends at the vertex, the
sets of ends at the corners of cubes being its simplices. -/
theorem exists_link_simplicialComplex {X : Type} [TopologicalSpace X] (K : CubeComplex X)
    (v : X) :
    ∃ L : AbstractSimplicialComplex
        {a : K.cell 1 × Bool // (K.map a.1 fun _ => endPoint a.2) = v},
      ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ ∃ (n : ℕ) (e : K.cell n) (c : Fin n → Bool),
        K.endsAt e c = Subtype.val ''
          (s : Set {a : K.cell 1 × Bool // (K.map a.1 fun _ => endPoint a.2) = v}) :=
  ⟨linkComplex K v, mem_linkComplex_iff K v⟩

/-- In a complex whose closed cubes embed and meet in common faces the links are simplicial
complexes in which a corner of an `n`-cube gives a simplex with `n` vertices, determined by
them. -/
theorem links_simplicial_of_embedded {X : Type} [TopologicalSpace X] (K : CubeComplex X)
    (hinj : ∀ (n : ℕ) (e : K.cell n), Function.Injective (K.map e))
    (hmeet : ∀ (n k : ℕ) (e : K.cell n) (f : K.cell k),
      (Set.range (K.map e) ∩ Set.range (K.map f)).Nonempty →
        ∃ (F : Set (Fin n)) (d : Fin n → Bool),
          Set.range (K.map e) ∩ Set.range (K.map f) =
            K.map e '' {x | ∀ i ∈ F, x i = endPoint (d i)}) :
    (∀ (n : ℕ) (e : K.cell n) (c : Fin n → Bool) (i j : Fin n) (a : K.End),
        K.IsEdgeAt e c i a → K.IsEdgeAt e c j a → i = j) ∧
      ∀ (n : ℕ) (e e' : K.cell (n + 1)) (c c' : Fin (n + 1) → Bool),
        K.endsAt e c = K.endsAt e' c' → e = e' ∧ c = c' :=
  links_simplicial_of_regular K hinj hmeet

/-- **The standing assumption of Aschenbrenner, Friedl and Wilton, in the form of Gromov's link
condition**: a cube complex is nonpositively curved exactly when the ends at a corner are
different, a corner is determined by them, and the links are flag, so that every boundary of an
`n`-simplex in a link, with `n ≥ 2`, bounds an `n`-simplex. -/
theorem isNonpositivelyCurved_iff_links_flag {X : Type} [TopologicalSpace X]
    (K : CubeComplex X) : K.IsNonpositivelyCurved ↔
      (∀ (n : ℕ) (e : K.cell n) (c : Fin n → Bool) (i j : Fin n) (a : K.End),
        K.IsEdgeAt e c i a → K.IsEdgeAt e c j a → i = j) ∧
      (∀ (n : ℕ) (e e' : K.cell (n + 1)) (c c' : Fin (n + 1) → Bool),
        K.endsAt e c = K.endsAt e' c' → e = e' ∧ c = c') ∧
      ∀ s : Finset K.End, 3 ≤ s.card →
        (∀ t ⊂ s, t.Nonempty → ∃ (n : ℕ) (e : K.cell n) (c : Fin n → Bool), K.endsAt e c = t) →
          ∃ (n : ℕ) (e : K.cell n) (c : Fin n → Bool), K.endsAt e c = s :=
  FurtherTheory.CubeComplexes.isNonpositivelyCurved_iff K

/-- At a vertex of the boundary of the 3-cube three ends form an empty triangle: every proper
nonempty set of them is the set of ends at a corner, and the three are not. So its link is not
flag. -/
theorem exists_link_not_flag :
    ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X) (s : Finset K.End), s.card = 3 ∧
      (∀ t ⊂ s, t.Nonempty → ∃ (n : ℕ) (e : K.cell n) (c : Fin n → Bool), K.endsAt e c = t) ∧
        ¬∃ (n : ℕ) (e : K.cell n) (c : Fin n → Bool), K.endsAt e c = s := by
  let s : Finset (Fin 12 × Bool) := {(0, false), (1, false), (8, false)}
  have hs : s.card = 3 := rfl
  refine ⟨cubeBoundary.Space, inferInstance, cubeBoundary.complex, s, hs,
    fun (t : Finset (Fin 12 × Bool)) (ht : t ⊂ s) (hne : t.Nonempty) => ?_,
    fun ⟨n, e, c, h⟩ => ?_⟩
  · have hcard : t.card < 3 := hs ▸ Finset.card_lt_card ht
    obtain hone | htwo : t.card = 1 ∨ t.card = 2 := by
      have := hne.card_pos
      omega
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hone
      exact ⟨1, a.1, fun _ => a.2,
        (endsAt_one cubeBoundary.complex a).trans (Finset.coe_singleton a).symm⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two (α := Fin 12 × Bool).1 htwo
      have key : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ (q : Fin 6) (c : Fin 2 → Bool),
          ∀ d : Fin 12 × Bool,
            (d = cubeBoundary.squareEnd q c 0 ∨ d = cubeBoundary.squareEnd q c 1) ↔
              (d = a ∨ d = b) := by decide +kernel
      have hmem : ∀ d ∈ ({a, b} : Finset (Fin 12 × Bool)), d ∈ s := fun d hd => ht.subset hd
      obtain ⟨q, c, hq⟩ := key a (hmem a (Finset.mem_insert_self a _)) b
        (hmem b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hab
      have hset : ({d | d = cubeBoundary.squareEnd q c 0 ∨ d = cubeBoundary.squareEnd q c 1} :
          Set (Fin 12 × Bool)) = ↑({a, b} : Finset (Fin 12 × Bool)) := by
        ext d
        simpa using hq d
      exact ⟨2, q, c, Eq.trans (Set.ext fun d => Fin.exists_fin_two.trans
        (or_congr (cubeBoundary.isEdgeAt_square q c 0 d) (cubeBoundary.isEdgeAt_square q c 1 d)))
        hset⟩
  · have hn : n ≤ 2 := by
      match n, e with
      | (_ + 3), e => exact (e : Empty).elim
      | 0, _ => omega
      | 1, _ => omega
      | 2, _ => omega
    choose f hf using fun a : (s : Set (Fin 12 × Bool)) =>
      (Set.ext_iff.1 h a.1).2 a.2
    have := Fintype.card_le_of_injective f fun a b hab =>
      Subtype.ext ((hf a).unique _ (hab ▸ hf b))
    simp [hs] at this
    omega

/-! ### Cubes glued along faces -/

/-- **A cube complex is the quotient of the disjoint union of its cubes by the isometric
identifications of faces**, by the map that the characteristic maps give. -/
theorem exists_homeomorph_gluedCubes {X : Type} [TopologicalSpace X] (K : CubeComplex X) :
    ∃ h : Quot (fun p q : Σ c : Σ n, K.cell n, Cube c.1 =>
        ∃ (n : ℕ) (e : K.cell (n + 1)) (i : Fin (n + 1)) (b : Bool) (e' : K.cell n)
          (σ : CubeIsometry n) (x : Cube n),
          (∀ y, K.map e (faceInclusion i b y) = K.map e' (σ.apply y)) ∧
            p = ⟨⟨n + 1, e⟩, faceInclusion i b x⟩ ∧ q = ⟨⟨n, e'⟩, σ.apply x⟩) ≃ₜ X,
      ∀ (n : ℕ) (e : K.cell n) (x : Cube n), h (Quot.mk _ ⟨⟨n, e⟩, x⟩) = K.map e x :=
  exists_homeomorph_quot K

/-- **The spaces with a cube complex structure are the finite-dimensional cell complexes whose
cells are cubes with combinatorial attaching maps**: the Hausdorff CW complexes of bounded
dimension in which each facet of each cell, parametrised by `[0,1]ⁿ`, is a cell after an isometry
of the cube. -/
theorem nonempty_iff_cwComplex (X : Type) [TopologicalSpace X] :
    Nonempty (CubeComplex X) ↔ T2Space X ∧
      ∃ C : Topology.CWComplex (Set.univ : Set X),
        (∃ N, ∀ n, N < n → IsEmpty (C.cell n)) ∧
        ∀ (n : ℕ) (e : C.cell (n + 1)) (i : Fin (n + 1)) (b : Bool),
          ∃ (e' : C.cell n) (σ : CubeIsometry n), ∀ x : Cube n,
            C.map (n + 1) e (fun j => 2 * (faceInclusion i b x j : ℝ) - 1) =
              C.map n e' (fun j => 2 * (σ.apply x j : ℝ) - 1) :=
  nonempty_iff_exists_cwComplex X

/-- Gluing needs isometries other than the identity: in the Möbius band of one square a side is
glued to an edge running backwards. -/
theorem exists_reversed_face :
    ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X) (e : K.cell 2) (i : Fin 2)
      (b : Bool) (e' : K.cell 1), ∀ x : Cube 1,
        K.map e (faceInclusion i b x) = K.map e' fun _ => unitInterval.symm (x 0) := by
  refine ⟨mobiusOne.Space, inferInstance, mobiusOne.complex, (0 : Fin 1), 0, true, (0 : Fin 3),
    fun x => (mobiusOne.cubeMap_eq_iff (n := 2) (m := 1) (0 : Fin 1) (0 : Fin 3) _ _).2 ?_⟩
  have hx : faceInclusion (n := 1) 0 true x = ![endPoint true, x 0] :=
    funext (Fin.forall_fin_two.2 ⟨by simp [faceInclusion], by simp [faceInclusion]⟩)
  rw [hx, position_fst]
  rfl

/-- A face inclusion preserves distances. -/
theorem dist_sq_faceInclusion {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x y : Cube n) :
    dist (toEuclidean (faceInclusion i b x)) (toEuclidean (faceInclusion i b y)) ^ 2 =
      dist (toEuclidean x) (toEuclidean y) ^ 2 := by
  rw [dist_sq_toEuclidean, dist_sq_toEuclidean, Fin.sum_univ_succAbove _ i]
  simp [faceInclusion]

/-- The coordinates of a cube may be named anew by any isometry, permutations included: the
cubes so reparametrised are again a cube complex, on the same space. -/
theorem exists_reparametrized {X : Type} [TopologicalSpace X] (K : CubeComplex X)
    (τ : ∀ n, K.cell n → CubeIsometry n) :
    ∃ L : CubeComplex X, ∃ h : L.cell = K.cell, ∀ (n : ℕ) (e : L.cell n) (x : Cube n),
      L.map e x = K.map (h ▸ e) ((τ n (h ▸ e)).apply x) := by
  have hc : ∀ {n : ℕ} (σ : CubeIsometry n), Continuous σ.apply := fun σ =>
    continuous_pi fun i => by
      cases hf : σ.flip i <;> simp only [CubeIsometry.apply, hf, Bool.false_eq_true, if_true,
        if_false] <;> fun_prop
  have hint : ∀ {n : ℕ} (σ : CubeIsometry n) (x : Cube n),
      IsInterior (σ.apply x) ↔ IsInterior x := fun σ x => by
    refine ⟨fun h j => ?_, fun h i => ?_⟩
    · have := h (σ.perm.symm j)
      simp only [CubeIsometry.apply, Equiv.apply_symm_apply] at this
      cases hf : σ.flip (σ.perm.symm j) <;>
        simp only [hf, Bool.false_eq_true, if_true, if_false, unitInterval.coe_symm_eq] at this <;>
        constructor <;> linarith [this.1, this.2]
    · have := h (σ.perm i)
      simp only [CubeIsometry.apply]
      cases σ.flip i <;>
        simp only [Bool.false_eq_true, if_true, if_false, unitInterval.coe_symm_eq] <;>
        constructor <;> linarith [this.1, this.2]
  have hinv : ∀ {n : ℕ} (σ : CubeIsometry n), ∃ ρ : CubeIsometry n,
      ∀ x, σ.apply (ρ.apply x) = x := fun σ => by
    have hb := bijective_apply σ
    obtain ⟨ρ, hρ⟩ := exists_eq_apply (Function.surjInv hb.2) fun x y => by
      rw [← dist_apply σ (Function.surjInv hb.2 x), Function.surjInv_eq hb.2,
        Function.surjInv_eq hb.2]
    exact ⟨ρ, fun x => by rw [← congrFun hρ x, Function.surjInv_eq hb.2]⟩
  refine ⟨{
    cell := K.cell
    map := fun {n} e => (K.map e).comp ⟨(τ n e).apply, hc _⟩
    exists_face := ?_
    existsUnique_interior := ?_
    isClosed_of_preimage := ?_
    finiteDimensional := K.finiteDimensional }, rfl, fun _ _ _ => rfl⟩
  · intro n e i b
    let σ := τ (n + 1) e
    let j := σ.perm.symm i
    have hj : ∀ x, σ.apply (faceInclusion i b x) j = endPoint (xor (σ.flip j) b) := fun x => by
      simp only [CubeIsometry.apply, j, Equiv.apply_symm_apply, faceInclusion,
        Fin.insertNth_apply_same]
      cases σ.flip (σ.perm.symm i) <;> cases b <;> simp [endPoint]
    let f : Cube n → Cube n := fun x => Fin.removeNth j (σ.apply (faceInclusion i b x))
    have hf : ∀ x, σ.apply (faceInclusion i b x) = faceInclusion j (xor (σ.flip j) b) (f x) :=
      fun x => by
        show _ = Fin.insertNth (α := fun _ => unitInterval) j (endPoint _) _
        rw [← hj x]
        exact (Fin.insertNth_self_removeNth (α := fun _ => unitInterval) j _).symm
    obtain ⟨ρ, hρ⟩ := exists_eq_apply f fun x y => by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← dist_sq_faceInclusion j (xor (σ.flip j) b),
        ← hf, ← hf, dist_apply, dist_sq_faceInclusion]
    obtain ⟨e', σ', h'⟩ := K.exists_face e j (xor (σ.flip j) b)
    obtain ⟨π, hπ⟩ := hinv (τ n e')
    obtain ⟨u, hu⟩ := exists_apply_comp σ' ρ
    obtain ⟨v, hv⟩ := exists_apply_comp π u
    refine ⟨e', v, fun x => ?_⟩
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [show (τ (n + 1) e).apply (faceInclusion i b x) = _ from hf x, h', hv, Function.comp_apply,
      hπ, hu, Function.comp_apply, ← congrFun hρ x]
  · intro x
    obtain ⟨⟨n, e, y⟩, ⟨hy, hx⟩, huniq⟩ := K.existsUnique_interior x
    obtain ⟨z, hz⟩ := (bijective_apply (τ n e)).2 y
    refine ⟨⟨n, e, z⟩, ⟨(hint _ _).1 (hz ▸ hy), by simpa [hz] using hx⟩, ?_⟩
    rintro ⟨m, e', z'⟩ ⟨hz', hx'⟩
    have := huniq ⟨m, e', (τ m e').apply z'⟩ ⟨(hint _ _).2 hz', by simpa using hx'⟩
    simp only [Sigma.mk.injEq] at this
    obtain ⟨rfl, h⟩ := this
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact congrArg (fun w => (⟨m, e', w⟩ : Σ n, K.cell n × Cube n))
      ((bijective_apply _).1 (h.trans hz.symm))
  · intro s hs
    refine K.isClosed_of_preimage s fun n e => ?_
    obtain ⟨π, hπ⟩ := hinv (τ n e)
    have := (hs n e).preimage (hc π)
    convert this using 1
    ext y
    simp [hπ]

/-- The cube `[0,1]ᴺ` is a cube complex with `C(N,n) 2ᴺ⁻ⁿ` cubes of dimension `n`; they embed,
and two of them meet in a common face: a regular complex of unit cubes. -/
theorem exists_standardCube (N : ℕ) : ∃ K : CubeComplex (Cube N),
    (∀ n, Nat.card (K.cell n) = N.choose n * 2 ^ (N - n)) ∧
    (∀ (n : ℕ) (e : K.cell n), Function.Injective (K.map e)) ∧
    ∀ (n k : ℕ) (e : K.cell n) (f : K.cell k),
      (Set.range (K.map e) ∩ Set.range (K.map f)).Nonempty →
        ∃ (F : Set (Fin n)) (d : Fin n → Bool),
          Set.range (K.map e) ∩ Set.range (K.map f) =
            K.map e '' {x | ∀ i ∈ F, x i = endPoint (d i)} :=
  ⟨StandardCube.complex N, card_face N, injective_map N, meetInFaces N⟩

end CubeComplex.Sanity
