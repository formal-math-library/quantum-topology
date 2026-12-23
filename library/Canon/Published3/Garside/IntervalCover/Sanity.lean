import Canon.Lemmas.GarsideBaxter.DualArtin.Lift
import Canon.Lemmas.GarsideBaxter.Polyhedron.IntervalFlag
import Canon.Lemmas.Links3.Coxeter.PermThreeLength
import Canon.Lemmas.Links3.Garside.IntervalCover
import Canon.Published3.Coxeter.DualArtin
import Canon.Published3.Garside.IntervalCover
import Canon.Published3.SimplicialComplex.FlagComplex.Sanity

/-!
# Tests for the universal cover of the interval complex

For the dual Artin group and its simple elements there is exactly one covering map, and its fibres
are the orbits of the group. The complex is the flag complex of the Cayley graph of the group for
the simple elements. Below a reflection it is a line, which the covering map wraps round a circle.
In the infinite dihedral group two reflections lie in a triangle with `1` only together with their
product.
-/

namespace Published3.IntervalCoverSanity

open GarsideBaxter GarsideBaxter.Polyhedron Equiv PermThree

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w : W}

/-- The simple element is the lift of the interval to the dual Artin group. -/
theorem simple_eq_dualLift :
    DualArtin.simple = fun u : reflectionInterval cs w => dualLift cs w u := by
  funext u
  obtain ⟨h, hl⟩ := (DualArtin.exists_factorization u.2).choose_spec
  have h' := dualLift_intervalWordProd (by rw [h]; exact u.2) (hl.trans (by rw [h]))
  rw [h] at h'
  exact h'.symm

open scoped Classical in
/-- For the dual Artin group there is exactly one covering map. -/
theorem existsUnique_isIntervalCoverMap :
    ∃! p, IsIntervalCoverMap (DualArtin.simple (cs := cs) (w := w)) p := by
  rw [simple_eq_dualLift]
  exact ⟨_, Links.IntervalCover.isIntervalCoverMap (isGradedMap_dualLift cs w), fun _ h =>
    Links.IntervalCover.isIntervalCoverMap_unique h
      (Links.IntervalCover.isIntervalCoverMap (isGradedMap_dualLift cs w))⟩

/-- The fibres of the covering map are the orbits of the group, for a map of the interval that is
compatible with products and lengths. -/
theorem apply_eq_apply_iff_of_isGradedMap {G : Type*} [Group G] [DecidableEq G] {φ : W → G}
    {deg : G → ℤ} (hφ : IsGradedMap cs w φ deg)
    {p : (Published3.intervalCover fun u : reflectionInterval cs w => φ u).realization.space →
      IntervalComplex cs w} (hp : IsIntervalCoverMap _ p)
    (z z' : (Published3.intervalCover fun u : reflectionInterval cs w => φ u).realization.space) :
    p z = p z' ↔ ∃ g : G, ∀ h, z.1 (g * h) = z'.1 h := by
  rw [Links.IntervalCover.isIntervalCoverMap_unique hp (Links.IntervalCover.isIntervalCoverMap hφ),
    (isQuotientCoveringMap_intervalCoverMap hφ).apply_eq_iff_mem_orbit]
  refine exists_congr fun g => ⟨fun h k => ?_, fun h => Realization.ext (funext fun k => ?_)⟩
  · have := congrFun (congrArg Realization.weight h) (g * k)
    rw [weight_smul] at this
    simpa [Links.IntervalCover.toRealization] using this.symm
  · rw [weight_smul]
    simpa [Links.IntervalCover.toRealization] using (h (g⁻¹ * k)).symm

open scoped Classical in
/-- The fibres of the covering map are the orbits of the dual Artin group, which acts by left
multiplication on the vertices. -/
theorem apply_eq_apply_iff
    {p : (Published3.intervalCover (DualArtin.simple (cs := cs) (w := w))).realization.space →
      IntervalComplex cs w} (hp : IsIntervalCoverMap DualArtin.simple p)
    (z z' : (Published3.intervalCover (DualArtin.simple (cs := cs) (w := w))).realization.space) :
    p z = p z' ↔ ∃ g : DualArtinGroup cs w, ∀ h, z.1 (g * h) = z'.1 h := by
  revert p z z'
  rw [simple_eq_dualLift]
  intro p hp z z'
  exact apply_eq_apply_iff_of_isGradedMap (isGradedMap_dualLift cs w) hp z z'

/-- For the dual Artin group the simplices are the sets of elements of the group any two of which
differ by a simple element. -/
theorem intervalCover_eq_flagComplex :
    Published3.intervalCover (DualArtin.simple (cs := cs) (w := w)) =
      (SimplicialComplex.flagComplex (SimpleGraph.mulCayley
        (Set.range (DualArtin.simple (cs := cs) (w := w))))).toPreAbstractSimplicialComplex := by
  have hL := isGradedMap_dualLift cs w
  have hmul : ∀ a ∈ reflectionInterval cs w, ∀ b ∈ reflectionInterval cs w,
      ∀ c ∈ reflectionInterval cs w, dualLift cs w a * dualLift cs w b = dualLift cs w c →
        a * b = c := fun a ha b hb c hc e => by
    have := congrArg (dualProj cs w) e
    rwa [map_mul, dualProj_dualLift ha, dualProj_dualLift hb, dualProj_dualLift hc] at this
  have hr : Set.range (fun u : reflectionInterval cs w => dualLift cs w u) =
      dualLift cs w '' reflectionInterval cs w := by
    rw [Set.image_eq_range]
  rw [simple_eq_dualLift, ← Links.IntervalCover.intervalCover_eq, intervalCover_eq_flag hL hmul, hr]
  have h1 : (1 : DualArtinGroup cs w) ∈ dualLift cs w '' reflectionInterval cs w :=
    ⟨1, one_mem_reflectionInterval cs w, hL.map_one⟩
  exact PreAbstractSimplicialComplex.ext (Set.ext fun s =>
    (SimplicialComplex.FlagComplexSanity.mem_flagComplex_mulCayley_iff h1 s).symm)

/-- An element of the interval other than `1` is a loop of the interval complex. -/
theorem isIntervalSimplex_loop {u : W} (hu : u ∈ reflectionInterval cs w) (h1 : u ≠ 1) :
    IsIntervalSimplex cs w fun _ : Fin 1 => u :=
  ⟨fun _ => ⟨h1, hu⟩, by simpa using hu, by simp⟩

/-- The permutations of three letters with their numbers of transpositions. -/
def withLength (u : Perm (Fin 3)) : Perm (Fin 3) × Multiplicative ℤ :=
  (u, Multiplicative.ofAdd (transpositions u : ℤ))

theorem isGradedMap_withLength (w : Perm (Fin 3)) :
    IsGradedMap (Perm.coxeterSystem 2) w withLength fun g => g.2.toAdd where
  map_mul a _ b _ _ h := by
    rw [reflectionLength_eq, reflectionLength_eq, reflectionLength_eq] at h
    simp [withLength, h]
  injOn a _ b _ h := congrArg Prod.fst h
  deg_mul g h := by simp
  deg_map a _ := by rw [reflectionLength_eq]; rfl

/-- The 3-cycle below which the interval lies spans an edge with `1`, and so do the translates. -/
theorem edge_mem (g : Perm (Fin 3) × Multiplicative ℤ) :
    {g, g * withLength (swap 0 1 * swap 1 2)} ∈ (Published3.intervalCover fun u :
      reflectionInterval (Perm.coxeterSystem 2) (swap 0 1 * swap 1 2) => withLength u).faces := by
  have hx := isIntervalSimplex_loop (cs := Perm.coxeterSystem 2)
    (self_mem_reflectionInterval _ (swap 0 1 * swap 1 2)) (by decide)
  refine ⟨Finset.insert_nonempty _ _, g, 1, _, hx, ?_⟩
  rw [funext (Links.IntervalCover.liftedVertex_eq withLength g hx)]
  rintro v hv
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact ⟨0, by simp [(isGradedMap_withLength 1).map_one]⟩
  · rw [Finset.mem_singleton.1 hv]
    exact ⟨1, by simp [Fin.partialProd]⟩

/-- Two transpositions do not span a triangle with `1`. -/
theorem triangle_notMem :
    {1, withLength (swap 0 1), withLength (swap 1 2)} ∉ (Published3.intervalCover fun u :
      reflectionInterval (Perm.coxeterSystem 2) (swap 0 1 * swap 1 2) => withLength u).faces := by
  rintro ⟨-, g, d, x, hx, h⟩
  rw [funext (Links.IntervalCover.liftedVertex_eq withLength g hx)] at h
  obtain ⟨i, hi⟩ := h (by simp : withLength (swap 0 1) ∈ _)
  obtain ⟨j, hj⟩ := h (by simp : withLength (swap 1 2) ∈ _)
  have hij : i = j := ((isGradedMap_withLength _).strictMono_deg hx g).injective (by
    simp only [hi, hj]
    decide)
  rw [← hij, hi] at hj
  exact absurd (congrArg Prod.fst hj) (by decide)

/-- The number of transpositions as a map to the infinite cyclic group. -/
def lengthMap (u : Perm (Fin 3)) : Multiplicative ℤ :=
  Multiplicative.ofAdd (transpositions u : ℤ)

/-- The interval below a transposition has two elements. -/
theorem mem_interval_swap (u : Perm (Fin 3)) :
    u ∈ reflectionInterval (Perm.coxeterSystem 2) (swap 0 1) ↔ u = 1 ∨ u = swap 0 1 := by
  rw [mem_reflectionInterval_iff]
  revert u
  decide

theorem isGradedMap_lengthMap :
    IsGradedMap (Perm.coxeterSystem 2) (swap 0 1) lengthMap fun g => g.toAdd where
  map_mul a _ b _ _ h := by
    rw [reflectionLength_eq, reflectionLength_eq, reflectionLength_eq] at h
    simp [lengthMap, h]
  injOn a ha b hb h := by
    rw [mem_interval_swap] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> revert h <;> decide
  deg_mul g h := by simp
  deg_map a _ := by rw [reflectionLength_eq]; rfl

/-- The loop of the interval complex below a transposition. -/
theorem isIntervalSimplex_swap :
    IsIntervalSimplex (Perm.coxeterSystem 2) (swap 0 1) fun _ : Fin 1 => swap 0 1 :=
  isIntervalSimplex_loop (self_mem_reflectionInterval _ _) (by decide)

/-- Below a reflection the cover is a line: its simplices are the integers and the pairs of
neighbours. -/
theorem mem_line_iff (s : Finset (Multiplicative ℤ)) :
    s ∈ (Published3.intervalCover fun u : reflectionInterval (Perm.coxeterSystem 2) (swap 0 1) =>
      lengthMap u).faces ↔ ∃ n, s = {n} ∨ s = {n, n * Multiplicative.ofAdd 1} := by
  have h1 : lengthMap 1 = 1 := by decide
  have hs1 : lengthMap (swap 0 1) = Multiplicative.ofAdd 1 := by decide
  constructor
  · rintro ⟨⟨y, hy⟩, g, d, x, hx, h⟩
    have hs (v : Multiplicative ℤ) (hv : v ∈ s) : v = g ∨ v = g * Multiplicative.ofAdd 1 := by
      obtain ⟨j, rfl⟩ := h hv
      rcases (mem_interval_swap _).1 (hx.blockProd_mem _ (Fin.zero_le j)) with hj | hj <;>
        simp [liftedVertex, hj, h1, hs1]
    by_cases h0 : g ∈ s
    · by_cases h1 : g * Multiplicative.ofAdd 1 ∈ s
      · refine ⟨g, .inr (Finset.ext fun v => ?_)⟩
        rw [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨hs v, ?_⟩
        rintro (rfl | rfl) <;> assumption
      · exact ⟨g, .inl (Finset.eq_singleton_iff_unique_mem.2
          ⟨h0, fun v hv => (hs v hv).resolve_right fun e => h1 (e ▸ hv)⟩)⟩
    · have h1 (v : Multiplicative ℤ) (hv : v ∈ s) : v = g * Multiplicative.ofAdd 1 :=
        (hs v hv).resolve_left fun e => h0 (e ▸ hv)
      exact ⟨_, .inl (Finset.eq_singleton_iff_unique_mem.2 ⟨h1 y hy ▸ hy, h1⟩)⟩
  · rintro ⟨n, h⟩
    have hs : s ⊆ {n, n * Multiplicative.ofAdd 1} := by
      rcases h with rfl | rfl <;> simp
    refine ⟨by rcases h with rfl | rfl <;> simp, n, 1, _, isIntervalSimplex_swap, fun v hv => ?_⟩
    rw [funext (Links.IntervalCover.liftedVertex_eq lengthMap n isIntervalSimplex_swap)]
    rcases Finset.mem_insert.1 (hs hv) with rfl | hv
    · exact ⟨0, by simp [h1]⟩
    · rw [Finset.mem_singleton.1 hv]
      exact ⟨1, by simp [Fin.partialProd, hs1]⟩

/-- The covering map wraps the line round a circle: the point a quarter of the way from the vertex
`0` to the vertex `1` goes to the point a quarter of the way round the loop. -/
theorem exists_isIntervalCoverMap_line :
    ∃ p, IsIntervalCoverMap (fun u : reflectionInterval (Perm.coxeterSystem 2) (swap 0 1) =>
      lengthMap u) p ∧
      ∃ z, z.1 = Finsupp.single 1 (3 / 4) + Finsupp.single (Multiplicative.ofAdd 1) (1 / 4) ∧
        ∀ t : stdSimplex ℝ (Fin 2), t 1 = 1 / 4 →
          p z = Quot.mk _ ⟨⟨1, ⟨fun _ => swap 0 1, isIntervalSimplex_swap⟩⟩, t⟩ := by
  have hp := Links.IntervalCover.isIntervalCoverMap isGradedMap_lengthMap
  have h01 : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd 1 := by decide
  have h1 : lengthMap 1 = 1 := by decide
  have hs1 : lengthMap (swap 0 1) = Multiplicative.ofAdd 1 := by decide
  refine ⟨_, hp, ⟨_, ?_⟩, rfl, fun t ht => ?_⟩
  · refine (Geometry.SimplicialComplex.mem_space_onFinsupp_iff_support _ _).2 ⟨fun v => ?_, ?_, ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> norm_num
    · rw [map_add]
      simp [Geometry.SimplicialComplex.coordSum]
      norm_num
    · refine ((Published3.intervalCover _).isRelLowerSet_faces
        ((mem_line_iff {1, Multiplicative.ofAdd 1}).2 ⟨1, .inr rfl⟩)).2 ?_ ⟨1, by simp [h01.symm]⟩
      refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_) <;>
        exact Finsupp.support_single_subset.trans (by simp)
  · refine hp 1 1 ⟨fun _ => swap 0 1, isIntervalSimplex_swap⟩ t _ ?_
    have h0 : t 0 = 3 / 4 := by
      have h := stdSimplex.sum_eq_one t
      rw [Fin.sum_univ_two, ht] at h
      linarith
    simp only [Links.IntervalCover.liftedVertex_eq]
    simp [Fin.partialProd, h1, hs1, h0, ht]

end Published3.IntervalCoverSanity
