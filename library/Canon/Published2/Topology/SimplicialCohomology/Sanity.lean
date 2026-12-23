import Canon.AlgebraicTopology.DeltaComplex.Cohomology
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex.Sanity
import Canon.Published2.Topology.SimplicialCohomology

/-!
# Tests for simplicial cohomology

* Cochains are the functions on simplices, and the coboundary of a cochain is the alternating sum
  of its values on the faces; the coboundary squares to zero.
* In degree `0` the cocycles are the functions on the vertices that are constant along edges, and
  there are no coboundaries but zero.
* In degree `1` the cohomology vanishes exactly when every function on the edges which is additive
  on the triangles is the difference of a function on the vertices.  With coefficients in `ℤ/2`
  these are the functions whose sum over the three sides of each triangle is zero.
* Values: the first cohomology of the hollow triangle is the coefficient module, that of the full
  triangle is zero; a complex with vertices only has no cohomology in positive degrees.
* For integral coefficients the coboundary is the one of the complex seen as a Δ-complex.
-/

namespace Published2.SimplicialCohomology.Tests

open AbstractSimplicialComplex AbstractSimplicialComplex.simplicialChainComplexTests Finset

universe u v w

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V)
  (R : Type v) [CommRing R] (M : Type w) [AddCommGroup M] [Module R M]

/-- The simplicial `q`-cochains of `K` with coefficients in `M`. -/
abbrev Cochain (q : ℕ) : Type (max u v w) :=
  (K.simplicialChainComplex R).X q →ₗ[R] M

/-- The value of a cochain on a simplex. -/
noncomputable def value {q : ℕ} (f : Cochain K R M q) (s : K.Simplex q) : M :=
  f (Finsupp.single s (1 : R) : K.Simplex q →₀ R)

/-- The cochain with given values on the simplices. -/
noncomputable def ofValues {q : ℕ} (φ : K.Simplex q → M) : Cochain K R M q :=
  (Finsupp.linearCombination R φ : (K.Simplex q →₀ R) →ₗ[R] M)

variable {K M}

/-- A cochain is determined by its values on the simplices. -/
theorem ext_value {q : ℕ} {f g : Cochain K R M q} (h : ∀ s, value K R M f s = value K R M g s) :
    f = g :=
  (Finsupp.lhom_ext' fun s => LinearMap.ext_ring (h s) :
    (f : (K.Simplex q →₀ R) →ₗ[R] M) = g)

/-- The values of a cochain on the simplices can be prescribed. -/
theorem value_ofValues {q : ℕ} (φ : K.Simplex q → M) (s : K.Simplex q) :
    value K R M (ofValues K R M φ) s = φ s :=
  (Finsupp.linearCombination_single R (1 : R) s).trans (one_smul R (φ s))

/-- The coboundary of a cochain takes on the simplex `⟨v₀, …, v_{q+1}⟩` the alternating sum of the
values of the cochain on the faces `⟨v₀, …, v̂_m, …, v_{q+1}⟩`. -/
theorem coboundary_single {q : ℕ} (f : (K.simplicialChainComplex R).X q →ₗ[R] M)
    (s : K.Simplex (q + 1)) :
    coboundary K R M q f (Finsupp.single s (1 : R) : K.Simplex (q + 1) →₀ R) =
      ∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) •
        f (Finsupp.single (s.deleteVertex m) (1 : R) : K.Simplex q →₀ R) := by
  have h : coboundary K R M q f (Finsupp.single s (1 : R) : K.Simplex (q + 1) →₀ R) =
      f (∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) • Finsupp.single (s.deleteVertex m) (1 : R) :
        K.Simplex q →₀ R) := congrArg f (d_single K R s)
  rw [h]
  refine (map_sum f _ _).trans (Finset.sum_congr rfl fun m _ => ?_)
  exact map_zsmul f _ _

/-- The coboundary of a cochain takes on the simplex `⟨v₀, …, v_{q+1}⟩` the alternating sum of the
values of the cochain on the faces `⟨v₀, …, v̂_m, …, v_{q+1}⟩`. -/
theorem value_coboundary {q : ℕ} (f : Cochain K R M q) (s : K.Simplex (q + 1)) :
    value K R M (coboundary K R M q f) s =
      ∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) • value K R M f (s.deleteVertex m) :=
  coboundary_single R f s

/-- The coboundary of the coboundary of a cochain vanishes. -/
theorem coboundary_coboundary {q : ℕ} (f : Cochain K R M q) :
    coboundary K R M (q + 1) (coboundary K R M q f) = 0 := by
  refine LinearMap.ext fun c => ?_
  have h := LinearMap.congr_fun (d_comp_d K R q) c
  exact (congrArg f h).trans (map_zero f)

/-- Every coboundary is a cocycle. -/
theorem coboundaries_le_cocycles (q : ℕ) : coboundaries K R M q ≤ cocycles K R M q := by
  cases q with
  | zero => exact bot_le
  | succ q =>
    rintro _ ⟨f, rfl⟩
    exact coboundary_coboundary R f

/-- The cohomology in degree `q` vanishes exactly when every `q`-cocycle is a coboundary. -/
theorem subsingleton_cohomology_iff (q : ℕ) :
    Subsingleton (cohomology K R M q) ↔ cocycles K R M q ≤ coboundaries K R M q := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]

section Zero

/-- A function on the vertices is a `0`-cocycle exactly when it takes equal values at the two ends
of every edge. -/
theorem mem_cocycles_zero_iff (f : Cochain K R M 0) :
    f ∈ cocycles K R M 0 ↔
      ∀ e : K.Simplex 1, value K R M f (e.deleteVertex 0) = value K R M f (e.deleteVertex 1) := by
  have h : ∀ e : K.Simplex 1, value K R M (coboundary K R M 0 f) e =
      value K R M f (e.deleteVertex 0) - value K R M f (e.deleteVertex 1) := fun e => by
    rw [value_coboundary, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  constructor
  · intro hf e
    have h0 : coboundary K R M 0 f = 0 := hf
    rw [← sub_eq_zero, ← h, h0]
    rfl
  · intro hf
    refine ext_value R fun e => ?_
    rw [h, hf e, sub_self]
    rfl

/-- The cohomology in degree `0` is the module of `0`-cocycles. -/
theorem exists_linearEquiv_cohomology_zero :
    ∃ e : cohomology K R M 0 ≃ₗ[R] cocycles K R M 0,
      ∀ f : cocycles K R M 0, e (Submodule.Quotient.mk f) = f := by
  have h : (coboundaries K R M 0).submoduleOf (cocycles K R M 0) = ⊥ :=
    (Submodule.comap_bot _).trans (Submodule.ker_subtype _)
  exact ⟨Submodule.quotEquivOfEqBot _ h, fun f => rfl⟩

variable (K M) in
/-- The cohomology in degree `0` of a nonempty complex with nonzero coefficients does not vanish:
the class of a nonzero constant function on the vertices is not zero. -/
theorem nontrivial_cohomology_zero [Nonempty V] [Nontrivial M] :
    Nontrivial (cohomology K R M 0) := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨v⟩ := ‹Nonempty V›
  let f : Cochain K R M 0 := ofValues K R M fun _ => m
  have hf : f ∈ cocycles K R M 0 := (mem_cocycles_zero_iff R f).2 fun e => by
    rw [value_ofValues, value_ofValues]
  refine ⟨⟨Submodule.Quotient.mk ⟨f, hf⟩, 0, fun h => hm ?_⟩⟩
  have h0 : f = 0 := (Submodule.Quotient.mk_eq_zero _).1 h
  have h1 := value_ofValues (K := K) R (fun _ => m) ⟨{v}, K.singleton_mem v, card_singleton v⟩
  exact h1.symm.trans (congrArg (value K R M · _) h0)

end Zero

section One

/-- The coboundary of a `1`-cochain on a triangle is the alternating sum of its values on the
three sides. -/
theorem value_coboundary_one (f : Cochain K R M 1) (t : K.Simplex 2) :
    value K R M (coboundary K R M 1 f) t = value K R M f (t.deleteVertex 0) -
      value K R M f (t.deleteVertex 1) + value K R M f (t.deleteVertex 2) := by
  rw [value_coboundary, Fin.sum_univ_three]
  simp [sub_eq_add_neg]

/-- The coboundary of a `0`-cochain on an edge is the difference of its values at the two ends. -/
theorem value_coboundary_zero (f : Cochain K R M 0) (e : K.Simplex 1) :
    value K R M (coboundary K R M 0 f) e =
      value K R M f (e.deleteVertex 0) - value K R M f (e.deleteVertex 1) := by
  rw [value_coboundary, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

variable (K M) in
/-- The first cohomology vanishes exactly when every function `φ` on the edges with
`φ⟨b, c⟩ - φ⟨a, c⟩ + φ⟨a, b⟩ = 0` for every triangle `⟨a, b, c⟩` is the difference
`φ⟨a, b⟩ = f b - f a` of a function `f` on the vertices. -/
theorem subsingleton_cohomology_one_iff :
    Subsingleton (cohomology K R M 1) ↔ ∀ φ : K.Simplex 1 → M,
      (∀ t : K.Simplex 2,
        φ (t.deleteVertex 0) - φ (t.deleteVertex 1) + φ (t.deleteVertex 2) = 0) →
      ∃ f : K.Simplex 0 → M, ∀ e : K.Simplex 1, φ e = f (e.deleteVertex 0) - f (e.deleteVertex 1) := by
  rw [subsingleton_cohomology_iff]
  constructor
  · intro h φ hφ
    have hc : ofValues K R M φ ∈ cocycles K R M 1 := ext_value R fun t => by
      rw [value_coboundary_one, value_ofValues, value_ofValues, value_ofValues, hφ]
      rfl
    obtain ⟨f, hf⟩ := h hc
    refine ⟨fun v => value K R M f v, fun e => ?_⟩
    rw [← value_coboundary_zero, hf, value_ofValues]
  · intro h f hf
    obtain ⟨g, hg⟩ := h (fun e => value K R M f e) fun t => by
      have h0 : coboundary K R M 1 f = 0 := hf
      rw [← value_coboundary_one, h0]
      rfl
    refine ⟨ofValues K R M g, ext_value R fun e => ?_⟩
    rw [value_coboundary_zero, value_ofValues, value_ofValues, ← hg]

/-- The sum over the faces of a simplex is the sum over its vertices. -/
theorem sum_deleteVertex {A : Type*} [AddCommMonoid A] {q : ℕ} (s : K.Simplex (q + 1))
    (g : Finset V → A) :
    ∑ m : Fin (q + 2), g (s.deleteVertex m).vertices = ∑ v ∈ s.vertices, g (s.vertices.erase v) := by
  conv_rhs => rw [← map_orderEmbOfFin_univ s.vertices s.card_eq]
  rw [sum_map, map_orderEmbOfFin_univ]
  rfl

variable (K) in
/-- The first cohomology with coefficients in `ℤ/2` vanishes exactly when every function on the
edges whose sum over the three sides of each triangle is zero is of the form
`{a, b} ↦ f a + f b` for a function `f` on the vertices. -/
theorem subsingleton_cohomology_one_zmod_two_iff :
    Subsingleton (cohomology K (ZMod 2) (ZMod 2) 1) ↔ ∀ φ : Finset V → ZMod 2,
      (∀ t ∈ K, t.card = 3 → ∑ v ∈ t, φ (t.erase v) = 0) →
      ∃ f : V → ZMod 2, ∀ e ∈ K, e.card = 2 → φ e = ∑ v ∈ e, f v := by
  have two : ∀ a b : ZMod 2, a - b = a + b := by decide
  have one : ∀ (f : V → ZMod 2) (e : K.Simplex 1),
      ∑ v ∈ e.vertices, f v = ∑ w ∈ (e.deleteVertex 0).vertices, f w +
        ∑ w ∈ (e.deleteVertex 1).vertices, f w := fun f e => by
    have h := sum_deleteVertex e fun s => ∑ w ∈ s, f w
    rw [Fin.sum_univ_two] at h
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 e.card_eq
    have ha : ({a, b} : Finset V).erase a = {b} := by
      rw [erase_insert (by simpa using hab)]
    have hb : ({a, b} : Finset V).erase b = {a} := by
      rw [pair_comm, erase_insert (by simpa using hab.symm)]
    rw [h, he, sum_pair hab, sum_pair hab, ha, hb, sum_singleton, sum_singleton, add_comm]
  rw [subsingleton_cohomology_one_iff]
  constructor
  · intro h φ hφ
    obtain ⟨f, hf⟩ := h (fun e => φ e.vertices) fun t => by
      have := hφ t.vertices t.mem t.card_eq
      rw [← sum_deleteVertex t φ, Fin.sum_univ_three] at this
      rw [two, this]
    refine ⟨fun v => f ⟨{v}, K.singleton_mem v, card_singleton v⟩, fun e he h2 => ?_⟩
    have key : ∀ s : K.Simplex 0, ∑ w ∈ s.vertices,
        f ⟨{w}, K.singleton_mem w, card_singleton w⟩ = f s := fun s => by
      obtain ⟨v, hv⟩ := card_eq_one.1 s.card_eq
      rw [hv, sum_singleton]
      exact congrArg f (Simplex.ext hv.symm)
    rw [one _ ⟨e, he, h2⟩, key, key, ← two]
    exact hf ⟨e, he, h2⟩
  · intro h φ hφ
    classical
    obtain ⟨f, hf⟩ := h (fun e => if he : e ∈ K ∧ e.card = 2 then φ ⟨e, he.1, he.2⟩ else 0)
      fun t ht h3 => by
        have := hφ ⟨t, ht, h3⟩
        rw [two] at this
        rw [← sum_deleteVertex ⟨t, ht, h3⟩
          fun e => if he : e ∈ K ∧ e.card = 2 then φ ⟨e, he.1, he.2⟩ else 0, Fin.sum_univ_three]
        have key : ∀ e : K.Simplex 1,
            (if he : e.vertices ∈ K ∧ e.vertices.card = 2 then φ ⟨e.vertices, he.1, he.2⟩ else 0) =
              φ e := fun e => dif_pos ⟨e.mem, e.card_eq⟩
        rw [key, key, key, this]
    refine ⟨fun s => ∑ w ∈ s.vertices, f w, fun e => ?_⟩
    rw [two, ← one, ← hf e.vertices e.mem e.card_eq, dif_pos ⟨e.mem, e.card_eq⟩]

end One

section Values

/-- A complex with vertices only has no cohomology in positive degrees. -/
theorem subsingleton_cohomology_bot (q : ℕ) :
    Subsingleton (cohomology (⊥ : AbstractSimplicialComplex V) R M (q + 1)) := by
  rw [subsingleton_cohomology_iff]
  intro f _
  have := isEmpty_simplex_bot (V := V) q
  have h : f = 0 := ext_value R fun s => isEmptyElim s
  rw [h]
  exact zero_mem _

/-- The cohomology in degree `0` of a complex with vertices only is the module of all functions on
the vertices. -/
theorem cocycles_zero_bot : cocycles (⊥ : AbstractSimplicialComplex V) R M 0 = ⊤ := by
  have := isEmpty_simplex_bot (V := V) 0
  exact eq_top_iff.2 fun f _ => (mem_cocycles_zero_iff R f).2 fun e => isEmptyElim e

end Values

section Triangle

variable {L : AbstractSimplicialComplex (Fin 3)}

/-- The coboundary of a `0`-cochain on the edge `⟨a, b⟩`, for `a < b`, is its value at `b` minus its
value at `a`. -/
theorem value_coboundary_edge (hL : HasEdges L) (g : Cochain L R M 0) {a b : Fin 3} (h : a < b) :
    value L R M (coboundary L R M 0 g) (edge hL a b h.ne) =
      value L R M g (vtx L b) - value L R M g (vtx L a) := by
  have h0 : (edge hL a b h.ne).deleteVertex 0 = vtx L b :=
    Simplex.ext (erase_orderEmbOfFin_pair_zero rfl h _)
  have h1 : (edge hL a b h.ne).deleteVertex 1 = vtx L a :=
    Simplex.ext (erase_orderEmbOfFin_pair_one rfl h _)
  rw [value_coboundary_zero, h0, h1]

/-- The value of a `1`-cochain on the chain `⟨0, 1⟩ + ⟨1, 2⟩ - ⟨0, 2⟩` that runs once around the
triangle, as a linear map. -/
noncomputable def evalCycle (hL : HasEdges L) : Cochain L R M 1 →ₗ[R] M :=
  LinearMap.applyₗ (triangleCycle R hL : (L.simplicialChainComplex R).X 1)

/-- The value of a `1`-cochain on the chain that runs once around the triangle. -/
theorem evalCycle_apply (hL : HasEdges L) (f : Cochain L R M 1) :
    evalCycle R hL f = value L R M f (edge hL 0 1 (by decide)) +
      value L R M f (edge hL 1 2 (by decide)) - value L R M f (edge hL 0 2 (by decide)) :=
  (map_sub (f : (L.Simplex 1 →₀ R) →ₗ[R] M) _ _).trans
    (congrArg (· - value L R M f (edge hL 0 2 (by decide))) (map_add _ _ _))

/-- On a complex with the three vertices and the three edges of a triangle, a `1`-cochain is a
coboundary exactly when it vanishes on the chain that runs once around the triangle. -/
theorem mem_coboundaries_one_iff (hL : HasEdges L) (f : Cochain L R M 1) :
    f ∈ coboundaries L R M 1 ↔ evalCycle R hL f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [evalCycle_apply, value_coboundary_edge R hL g (by decide),
      value_coboundary_edge R hL g (by decide), value_coboundary_edge R hL g (by decide)]
    abel
  · intro hf
    rw [evalCycle_apply] at hf
    let g : Fin 3 → M := ![0, value L R M f (edge hL 0 1 (by decide)),
      value L R M f (edge hL 0 2 (by decide))]
    have hg : ∀ v, value L R M (ofValues L R M fun s => ∑ w ∈ s.vertices, g w) (vtx L v) = g v :=
      fun v => (value_ofValues R _ _).trans (sum_singleton _ _)
    refine ⟨ofValues L R M fun s => ∑ w ∈ s.vertices, g w, ext_value R fun e => ?_⟩
    rcases eq_edge hL e with rfl | rfl | rfl
    · rw [value_coboundary_edge R hL _ (by decide), hg, hg]
      exact sub_zero _
    · rw [value_coboundary_edge R hL _ (by decide), hg, hg]
      exact sub_eq_of_eq_add' (sub_eq_zero.1 hf).symm
    · rw [value_coboundary_edge R hL _ (by decide), hg, hg]
      exact sub_zero _

variable (M) in
/-- The first cohomology of the full triangle vanishes. -/
theorem subsingleton_cohomology_one_top :
    Subsingleton (cohomology (⊤ : AbstractSimplicialComplex (Fin 3)) R M 1) := by
  rw [subsingleton_cohomology_iff]
  intro f hf
  rw [mem_coboundaries_one_iff R hasEdges_top]
  have h : f (simplicialBoundaryMap (⊤ : AbstractSimplicialComplex (Fin 3)) R 1
      (Finsupp.single topTriangle 1)) = 0 :=
    (congrArg f (LinearMap.congr_fun (d_hom _ R 1) _).symm).trans (LinearMap.congr_fun hf _)
  rw [simplicialBoundaryMap_single_topTriangle] at h
  exact h

variable (M) in
/-- The first cohomology of the hollow triangle is the coefficient module: the class of a cocycle
goes to its value on the chain that runs once around the triangle. -/
theorem exists_linearEquiv_cohomology_one_hollowTriangle :
    ∃ e : cohomology hollowTriangle R M 1 ≃ₗ[R] M, ∀ f : cocycles hollowTriangle R M 1,
      e (Submodule.Quotient.mk f) = evalCycle R hasEdges_hollowTriangle f.1 := by
  let ev : cocycles hollowTriangle R M 1 →ₗ[R] M :=
    (evalCycle R hasEdges_hollowTriangle).comp (Submodule.subtype _)
  have hker : (coboundaries hollowTriangle R M 1).submoduleOf (cocycles hollowTriangle R M 1) =
      LinearMap.ker ev := by
    ext f
    exact mem_coboundaries_one_iff R hasEdges_hollowTriangle f.1
  have hsurj : Function.Surjective ev := fun m => by
    have := isEmpty_simplex_hollowTriangle 0
    let φ : Finset (Fin 3) → M := fun s => if s = {0, 1} then m else 0
    let c : Cochain hollowTriangle R M 1 := ofValues hollowTriangle R M fun s => φ s.vertices
    refine ⟨⟨c, ext_value R fun s => isEmptyElim s⟩, ?_⟩
    refine (evalCycle_apply R hasEdges_hollowTriangle c).trans ?_
    rw [value_ofValues, value_ofValues, value_ofValues]
    have h12 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have h02 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    simp only [edge, φ, if_neg h12, if_neg h02, if_true, add_zero, sub_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (ev.quotKerEquivOfSurjective hsurj),
    fun f => rfl⟩

end Triangle

section SemiSimplicial

open CategoryTheory Opposite Simplicial

/-- The face of a simplex on the vertices selected by an increasing map of their numbers. -/
def select {q r : ℕ} (f : Fin (r + 1) ↪o Fin (q + 1)) (s : K.Simplex q) : K.Simplex r where
  vertices := univ.map (f.trans s.vertex).toEmbedding
  mem := (K.isRelLowerSet_faces s.mem).2 (fun v hv => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 hv
    exact s.vertex_mem _) univ_nonempty.map
  card_eq := by rw [card_map, card_univ, Fintype.card_fin]

/-- The vertices of a selected face, in increasing order, are the selected vertices. -/
theorem vertex_select {q r : ℕ} (f : Fin (r + 1) ↪o Fin (q + 1)) (s : K.Simplex q) :
    (select f s).vertex = f.trans s.vertex :=
  (orderEmbOfFin_unique' _ fun i => mem_map_of_mem _ (mem_univ i)).symm

/-- A simplex is determined by the increasing list of its vertices. -/
theorem eq_of_vertex {q : ℕ} {s t : K.Simplex q} (h : ∀ i, s.vertex i = t.vertex i) : s = t :=
  Simplex.ext (by
    rw [← map_orderEmbOfFin_univ s.vertices s.card_eq, ← map_orderEmbOfFin_univ t.vertices t.card_eq]
    exact congrArg (fun f : Fin (q + 1) ↪o V => univ.map f.toEmbedding) (RelEmbedding.ext h))

variable (K) in
/-- The semi-simplicial set of a simplicial complex with ordered vertices: its `n`-simplices are
those of `K`, and an injection selects some of the vertices of a simplex. -/
def semiSimplicialSet : SemiSimplicialObject (Type u) where
  obj n := K.Simplex n.unop.len
  map f := TypeCat.ofHom (select (SemiSimplexCategory.homEquiv f.unop))
  map_id n := ConcreteCategory.hom_ext _ _ fun s =>
    Simplex.ext (map_orderEmbOfFin_univ s.vertices s.card_eq)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s => eq_of_vertex fun i => by
    change (select _ s).vertex i = (select _ (select _ s)).vertex i
    rw [vertex_select, vertex_select, vertex_select, unop_comp, SemiSimplexCategory.homEquiv_comp]
    rfl

/-- The faces of the semi-simplicial set of `K` are those of `K`. -/
theorem δ_semiSimplicialSet {q : ℕ} (m : Fin (q + 2)) (s : K.Simplex (q + 1)) :
    SemiSimplicialObject.δ (semiSimplicialSet K) m s = s.deleteVertex m :=
  eq_of_vertex fun i => by
    change (select _ s).vertex i = _
    rw [vertex_select, vertex_deleteVertex]
    rfl

/-- The coboundary is the one of the semi-simplicial set of `K`, that is of `K` as a Δ-complex,
whose cochains are the functions on the simplices. -/
theorem coboundary_semiSimplicialSet {q : ℕ} (f : Cochain K ℤ M q) (s : K.Simplex (q + 1)) :
    (SemiSimplicialObject.coboundary (semiSimplicialSet K) M q).hom (fun t => value K ℤ M f t) s =
      value K ℤ M (coboundary K ℤ M q f) s := by
  let F : Fin (q + 2) → (K.Simplex q → M) →ₗ[ℤ] (K.Simplex (q + 1) → M) := fun j =>
    ((-1) ^ (j : ℕ) : ℤ) •
      LinearMap.funLeft ℤ M (SemiSimplicialObject.δ (semiSimplicialSet K) j : _ → _)
  have h : (∑ j, F j) (fun t => value K ℤ M f t) s = ∑ j, F j (fun t => value K ℤ M f t) s := by
    rw [LinearMap.sum_apply, Finset.sum_apply]
  refine Eq.trans (h.trans ?_) (value_coboundary ℤ f s).symm
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun t => ((-1) ^ (j : ℕ) : ℤ) • value K ℤ M f t) (δ_semiSimplicialSet j s)

end SemiSimplicial

end Published2.SimplicialCohomology.Tests
