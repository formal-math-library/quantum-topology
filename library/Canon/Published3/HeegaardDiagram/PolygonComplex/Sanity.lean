/-
Tests for the combinatorial complex of a nice Heegaard diagram.
-/
import Canon.HeegaardFloer.Holomorphic.HatComplex.Sanity
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairComplex
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairClasses
import Canon.Lemmas.GridConcordance.Mirror.TildeComplex
import Canon.Lemmas.Links3.HeegaardDiagram.GreatCircles
import Canon.Lemmas.Links3.HeegaardDiagram.GridPolygonChains
import Canon.Lemmas.Links3.HeegaardDiagram.PolygonComplex
import Canon.Lemmas.Links3.HeegaardDiagram.TwoChain
import Canon.Models.FloerAnalysis.NiceSphereBigon
import Canon.Published3.Grid.TildeDifferential
import Canon.Published3.HeegaardDiagram.PolygonComplex

/-!
# Tests for the combinatorial complex of a nice Heegaard diagram

The two great circles of the Riemann sphere with two basepoints are a Heegaard diagram of the
three-sphere.  Two bigons go from one of its generators to the other; they cancel, and the homology
has rank two, as it should with two basepoints.  With one more basepoint, in one of these bigons,
the other one is left, and the homology vanishes.

The circles of a grid diagram on the torus, with basepoints at its `O`s, are another diagram of the
three-sphere.  Here there are only squares, the empty rectangles, and the complex is the complex
`C̃` of the grid diagram.
-/

noncomputable section

namespace Published3.HeegaardDiagram.PolygonComplexSanity

open Set FloerAnalysis HeegaardFloer

open HeegaardFloer.SphereMaslov Canon.Models.RiemannSphereOnePoint OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

section Polygons

open FloerAnalysis.GreatCircles FloerAnalysis.NiceSphere

/-- The point measure at a crossing of a function constant on the regions is the mean of its four
values. -/
theorem pointMeasureAt_greatCircles {f : OnePoint ℂ → ℤ} {n : Fin 4 → ℤ}
    (hf : ∀ i, ∀ x ∈ sphereRegion i, f x = n i) {p : OnePoint ℂ}
    (hp : IsCrossing realCircle unitCircle p) :
    pointMeasureAt realCircle unitCircle f p = (∑ i, (n i : ℚ)) / 4 := by
  have hconst : ∀ R ∈ regions realCircle unitCircle, ∀ q ∈ R, ∀ q' ∈ R, f q = f q' := by
    rw [DomainSanity.regions_greatCircles]
    rintro _ ⟨i, rfl⟩ q hq q' hq'
    rw [hf i q hq, hf i q' hq']
  have hsum : ∀ t : ZMod 4 ≃ Fin 4, ∑ j, (n (t j) : ℚ) = ∑ i, (n i : ℚ) := fun t =>
    t.sum_comp fun i => (n i : ℚ)
  rcases eq_one_or_neg_one_of_isCrossing hp with rfl | rfl
  · rw [DomainSanity.pointMeasureAt_eq (isCrossingChart_greatCircles (Or.inl rfl)) hconst
      (fun j => quadrantPoint (crossingChartAt 1 one_ne_zero) j)
      fun j => DomainSanity.quadrantPoint_mem _ j,
      ← hsum (Equiv.ofBijective quarterRegionOne (by decide))]
    exact congrArg (· / 4) (Finset.sum_congr rfl fun j _ =>
      congrArg Int.cast (hf _ _ (crossingMap_quarter_mem j).1))
  · rw [DomainSanity.pointMeasureAt_eq (isCrossingChart_greatCircles (Or.inr rfl)) hconst
      (fun j => quadrantPoint (crossingChartAt (-1) (by simp)) j)
      fun j => DomainSanity.quadrantPoint_mem _ j,
      ← hsum (Equiv.ofBijective quarterRegionNegOne (by decide))]
    exact congrArg (· / 4) (Finset.sum_congr rfl fun j _ =>
      congrArg Int.cast (hf _ _ (crossingMap_quarter_mem j).2))

/-- A single region as a 2-chain has the indicator of the region as multiplicities. -/
theorem multiplicity_single_greatCircleRegion (i : Fin 4) : TwoChain.multiplicity
    (Finsupp.single (greatCircleRegion i) 1 : TwoChain realCircle unitCircle) =
      (sphereRegion i).indicator 1 :=
  funext fun p => (TwoChain.multiplicity_single _ _ p).trans rfl

/-- An empty polygon of the two great circles is one of the four regions. -/
theorem exists_single_of_isPolygonDomain {m : ℕ} (hm : m ≠ 0)
    {x y : SymmetricProductSpace (OnePoint ℂ) 1} {φ : TwoChain realCircle unitCircle}
    (h : IsPolygonDomain realCircle unitCircle m x y φ.multiplicity) :
    ∃ i, φ = Finsupp.single (greatCircleRegion i) 1 := by
  classical
  obtain ⟨-, h01, -, hcard, -, -⟩ := h
  have hval : ∀ i, ∀ q ∈ sphereRegion i, φ.multiplicity q = φ (greatCircleRegion i) :=
    fun i q hq => φ.multiplicity_of_mem (greatCircleRegion i) hq
  obtain ⟨p, hp, hp4⟩ := encard_ne_zero.1 (hcard.trans_ne (by simpa using hm))
  rw [pointMeasureAt_greatCircles hval hp] at hp4
  have hsum : ∑ i, φ (greatCircleRegion i) = 1 := by
    have : ∑ i, (φ (greatCircleRegion i) : ℚ) = 1 := by linarith
    exact_mod_cast this
  have h01' : ∀ i, φ (greatCircleRegion i) = 0 ∨ φ (greatCircleRegion i) = 1 := fun i =>
    hval i _ (regionPoint_mem i) ▸ h01 _ (mem_offCurves_of_mem_sphereRegion (regionPoint_mem i))
  obtain ⟨i, hi⟩ : ∃ i, φ (greatCircleRegion i) = 1 := by
    by_contra! hne
    rw [Finset.sum_eq_zero fun i _ => (h01' i).resolve_right (hne i)] at hsum
    exact zero_ne_one hsum
  refine ⟨i, Finsupp.ext fun R => ?_⟩
  obtain ⟨j, rfl⟩ := bijective_greatCircleRegion.2 R
  rcases eq_or_ne j i with rfl | hne
  · rw [hi, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne fun h => hne (bijective_greatCircleRegion.1 h)]
    refine (h01' j).resolve_right fun hj => ?_
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
      fun l _ _ => (h01' l).elim ge_of_eq fun h => zero_le_one.trans_eq h.symm
    rw [hsum, Finset.sum_pair hne.symm, hi, hj] at h2
    norm_num at h2

/-- A class with the domain of one region goes from the first corner of the region to the second. -/
theorem corner_eq_of_isDomain {i : Fin 4} {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    {u : WhitneyClass (torus realCircle) (torus unitCircle) (SymmetricProductSpace.mk (pt s))
      (SymmetricProductSpace.mk (pt t))}
    (hu : IsDomain realCircle unitCircle u ((sphereRegion i).indicator 1)) :
    corner i = s ∧ -corner i = t := by
  obtain ⟨n, hn, -, hm⟩ := SpherePair.exists_turns_class rfl rfl hs ht rfl rfl u
  have hj : ∀ j, n j = if j = i then 1 else 0 := fun j => by
    refine (hm j _ ((hu _ (mem_offCurves_of_mem_sphereRegion (regionPoint_mem j)) _).2
      rfl)).symm.trans ?_
    split_ifs with h
    · exact indicator_of_mem (f := (1 : OnePoint ℂ → ℤ)) (h ▸ regionPoint_mem j)
    · exact indicator_of_notMem (disjoint_left.1 (disjoint_sphereRegion h) (regionPoint_mem j)) _
  have he : ∀ i : Fin 4, ((if 0 = i then 1 else 0) + (if 3 = i then 1 else 0) -
      (if 1 = i then 1 else 0) - if 2 = i then 1 else 0 : ℤ) = ![1, -1, -1, 1] i := by decide
  rw [hj, hj, hj, hj, he] at hn
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> fin_cases i <;>
    first | (simp [corner]; done) | exact absurd hn (by norm_num)

open Classical in
/-- **The empty polygons of the two great circles**: from `s` to `t` there are as many, modulo two,
as there are regions without a basepoint whose first corner is `s` and whose second corner is
`t`. -/
theorem polygonCount_greatCircles {k : ℕ} (w : Fin k → Fin 4) {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) :
    polygonCount realCircle unitCircle (fun m => ((regionPoint (w m) : ℂ) : OnePoint ℂ))
        (SymmetricProductSpace.mk (pt s)) (SymmetricProductSpace.mk (pt t)) =
      ((Finset.univ.filter fun i => (corner i = s ∧ -corner i = t) ∧ ∀ m, w m ≠ i).card :
        ZMod 2) := by
  have hw : ∀ m, ((regionPoint (w m) : ℂ) : OnePoint ℂ) ∈ offCurves realCircle unitCircle :=
    fun m => mem_offCurves_of_mem_sphereRegion (regionPoint_mem _)
  have hfree : ∀ {i : Fin 4} {x y} {u : WhitneyClass (torus realCircle) (torus unitCircle) x y},
      IsDomain realCircle unitCircle u ((sphereRegion i).indicator 1) →
      (IsWFree realCircle unitCircle (fun m => ((regionPoint (w m) : ℂ) : OnePoint ℂ)) u ↔
        ∀ m, w m ≠ i) := fun {i x y u} hu => by
    rw [hu.isWFree_iff hw]
    refine forall_congr' fun m => ?_
    rw [indicator_apply_eq_zero]
    refine ⟨fun h he => one_ne_zero (h (he ▸ regionPoint_mem _)), fun h hm => ?_⟩
    exact absurd hm (disjoint_left.1 (disjoint_sphereRegion h) (regionPoint_mem _))
  rw [polygonCount, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective (f := fun i => (Finsupp.single (greatCircleRegion i) 1 :
      TwoChain realCircle unitCircle)) _ fun i j h =>
        bijective_greatCircleRegion.1 (Finsupp.single_left_injective one_ne_zero h)]
  refine congrArg (fun A : Set (TwoChain realCircle unitCircle) => (A.ncard : ZMod 2)) ?_
  ext φ
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := h.elim (fun h => exists_single_of_isPolygonDomain one_ne_zero h.1)
      fun h => exists_single_of_isPolygonDomain two_ne_zero h.1
    obtain ⟨u, hu, huw⟩ := h.elim And.right And.right
    rw [multiplicity_single_greatCircleRegion] at hu
    exact ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      corner_eq_of_isDomain hs ht hu, (hfree hu).1 huw⟩), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨-, ⟨h1, h2⟩, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    refine Or.inl ?_
    rw [multiplicity_single_greatCircleRegion, ← h1, ← h2]
    exact ⟨isEmptyPolygon_region i, _, isDomain_bigonClass i, (hfree (isDomain_bigonClass i)).2 h3⟩

end Polygons

/-- A complex with the basis `x`, `y` and the differential `x ↦ y ↦ 0` has no homology. -/
theorem subsingleton_of_pair {ι : Type*} {D : (ι →₀ ZMod 2) →ₗ[ZMod 2] (ι →₀ ZMod 2)} {x y : ι}
    (hxy : x ≠ y) (hι : ∀ i, i = x ∨ i = y) (hx : D (Finsupp.single x 1) = Finsupp.single y 1)
    (hy : D (Finsupp.single y 1) = 0) : Subsingleton (differentialHomology D) := by
  refine (HatComplexSanity.subsingleton_differentialHomology_iff _).2 fun v hv => ?_
  have hsum : v = v x • Finsupp.single x 1 + v y • Finsupp.single y 1 := by
    ext i
    rcases hι i with rfl | rfl <;> simp [hxy, hxy.symm]
  have hv' : D v = v x • Finsupp.single y 1 := by
    conv_lhs => rw [hsum]
    rw [map_add, _root_.map_smul, _root_.map_smul, hx, hy, smul_zero, add_zero]
  have h0 : v x = 0 := by
    simpa using DFunLike.congr_fun (hv'.symm.trans (LinearMap.mem_ker.1 hv)) y
  rw [h0, zero_smul, zero_add] at hsum
  exact ⟨v y • Finsupp.single x 1,
    (_root_.map_smul _ _ _).trans ((congrArg (v y • ·) hx).trans hsum.symm)⟩

section Complex

open FloerAnalysis.SpherePair

/-- The differential of the two great circles with basepoints in the given regions. -/
abbrev sphereBoundary {k : ℕ} (w : Fin k → Fin 4) :
    (diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2] (diagram.Generator →₀ ZMod 2) :=
  polygonBoundary (range ∘ diagram.lower) (range ∘ diagram.upper) fun m => regionMark (w m)

open Classical in
/-- Its matrix entries: the regions without a basepoint that go from `s` to `t`. -/
theorem sphereBoundary_apply {k : ℕ} (w : Fin k → Fin 4) {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) {x y : diagram.Generator} (hx : x.1 = SymmetricProductSpace.mk (pt s))
    (hy : y.1 = SymmetricProductSpace.mk (pt t)) :
    sphereBoundary w (Finsupp.single x 1) y =
      ((Finset.univ.filter fun i => (corner i = s ∧ -corner i = t) ∧ ∀ m, w m ≠ i).card :
        ZMod 2) := by
  have := diagram.finite_generator
  refine (polygonBoundary_single_apply x y).trans ?_
  rw [hx, hy, ← polygonCount_greatCircles w hs ht]
  exact congrArg₂ (fun a b : Fin 1 → Set (OnePoint ℂ) => polygonCount a b
    (fun m => regionMark (w m)) (SymmetricProductSpace.mk (pt s)) (SymmetricProductSpace.mk (pt t)))
    curves_eq.1 curves_eq.2

/-- The matrix entries at the generators `1` and `-1`: the upper half disc and the lower half of its
complement go from `-1` to `1`, the other two regions from `1` to `-1`. -/
theorem sphereBoundary_entries {k : ℕ} (w : Fin k → Fin 4) :
    sphereBoundary w (Finsupp.single plus 1) plus = 0 ∧
      sphereBoundary w (Finsupp.single minus 1) minus = 0 ∧
      sphereBoundary w (Finsupp.single plus 1) minus =
        (({1, 2} : Finset (Fin 4)).filter fun i => ∀ m, w m ≠ i).card ∧
      sphereBoundary w (Finsupp.single minus 1) plus =
        (({0, 3} : Finset (Fin 4)).filter fun i => ∀ m, w m ≠ i).card := by
  classical
  have h1 : plus.1 = SymmetricProductSpace.mk (pt (1 : ℝ)) := by
    rw [Complex.ofReal_one]
    rfl
  have h2 : minus.1 = SymmetricProductSpace.mk (pt (-1 : ℝ)) := by
    rw [Complex.ofReal_neg, Complex.ofReal_one]
    rfl
  rw [sphereBoundary_apply w (Or.inl rfl) (Or.inl rfl) h1 h1,
    sphereBoundary_apply w (Or.inr rfl) (Or.inr rfl) h2 h2,
    sphereBoundary_apply w (Or.inl rfl) (Or.inr rfl) h1 h2,
    sphereBoundary_apply w (Or.inr rfl) (Or.inl rfl) h2 h1]
  have hc : ∀ i, corner i = if i = 1 ∨ i = 2 then 1 else -1 := fun i => by
    fin_cases i <;> rfl
  have h : ∀ {A B : Finset (Fin 4)}, A = B → ((A.card : ℕ) : ZMod 2) = (B.card : ℕ) :=
    fun h => h ▸ rfl
  have h12 : (1 : ℂ) ≠ -1 := by norm_num
  refine ⟨h (B := ∅) ?_, h (B := ∅) ?_, h ?_, h ?_⟩ <;>
  · ext i
    simp only [Complex.ofReal_one, Complex.ofReal_neg, hc]
    fin_cases i <;> simp [h12, h12.symm]

/-- With a basepoint in each of the two regions from `-1` to `1` the two bigons from `1` to `-1`
cancel. -/
theorem sphereBoundary_eq_zero : sphereBoundary ![0, 3] = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := sphereBoundary_entries ![0, 3]
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  rcases generator_cases x with rfl | rfl <;> rcases generator_cases y with rfl | rfl
  exacts [h1, h3.trans (by decide), h4.trans (by decide), h2]

/-- **The sphere with two basepoints**: the homology of this Heegaard diagram of the three-sphere
has rank two. -/
theorem finrank_polygonHomology_sphere : Module.finrank (ZMod 2)
    (polygonHomology (range ∘ diagram.lower) (range ∘ diagram.upper) diagram.w) = 2 := by
  obtain ⟨e⟩ := HatComplexSanity.differentialHomology_zero (V := diagram.Generator →₀ ZMod 2)
  have h : polygonBoundary (range ∘ diagram.lower) (range ∘ diagram.upper) diagram.w = 0 :=
    sphereBoundary_eq_zero
  have := Fintype.ofEquiv _ pairEquiv
  rw [polygonHomology, h, e.finrank_eq, Module.finrank_finsupp_self, ← Fintype.card_congr pairEquiv,
    Fintype.card_fin]

/-- With a third basepoint, in one of the two bigons, the other bigon is left. -/
theorem sphereBoundary_plus :
    sphereBoundary ![0, 3, 1] (Finsupp.single plus 1) = Finsupp.single minus 1 ∧
      sphereBoundary ![0, 3, 1] (Finsupp.single minus 1) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := sphereBoundary_entries ![0, 3, 1]
  constructor <;> ext y <;> rcases generator_cases y with rfl | rfl
  · rw [h1, Finsupp.single_eq_of_ne plus_ne_minus]
  · rw [h3, Finsupp.single_eq_same]
    decide
  · exact h4.trans (by decide)
  · exact h2

/-- Then every cycle is a boundary. -/
theorem subsingleton_polygonHomology : Subsingleton
    (polygonHomology (range ∘ diagram.lower) (range ∘ diagram.upper)
      fun m => regionMark (![0, 3, 1] m)) :=
  subsingleton_of_pair plus_ne_minus generator_cases sphereBoundary_plus.1 sphereBoundary_plus.2

end Complex

section Grid

open FloerAnalysis.Grid SymmetricProductSpace

variable {n k : ℕ}

/-- **The torus of a grid diagram**: between two grid states there are as many empty polygons,
modulo two, as there are empty rectangles without a basepoint. -/
theorem polygonCount_grid (hn : n ≠ 0) (q : Fin k → Fin n × Fin n) (x y : Grid.State n) :
    polygonCount (range ∘ horizontal n) (range ∘ vertical n)
        (fun m => squareCentre n (q m).1 (q m).2) (mk (stateTuple n x)) (mk (stateTuple n y)) =
      ((Finset.univ.filter fun r : Grid.EmptyRectB n =>
        r.src = x ∧ r.tgt = y ∧ ∀ m, r.rect.chain (q m) = 0).card : ZMod 2) := by
  rw [polygonCount, ← ncard_isEmptyPolygon_grid hn]
  refine congrArg (fun A : Set (TwoChain _ _) => (A.ncard : ZMod 2)) ?_
  exact Set.ext fun φ => or_iff_right not_isEmptyPolygon_one_grid

/-- Two `α`-curves and two `β`-curves cut the torus into four squares.  With a basepoint in one of
the two squares from a generator to the other one, the other square is left; the two squares in the
other direction cancel. -/
theorem polygonCount_square :
    polygonCount (range ∘ horizontal 2) (range ∘ vertical 2) (fun _ : Fin 1 => squareCentre 2 0 0)
        (mk (stateTuple 2 1)) (mk (stateTuple 2 (Equiv.swap 0 1))) = 1 ∧
      polygonCount (range ∘ horizontal 2) (range ∘ vertical 2)
        (fun _ : Fin 1 => squareCentre 2 0 0)
        (mk (stateTuple 2 (Equiv.swap 0 1))) (mk (stateTuple 2 1)) = 0 := by
  constructor
  · exact (polygonCount_grid two_ne_zero (fun _ => (0, 0)) _ _).trans (by decide +kernel)
  · exact (polygonCount_grid two_ne_zero (fun _ => (0, 0)) _ _).trans (by decide +kernel)

/-- The two generators of the torus with these curves. -/
theorem gridGenerators_two_cases
    (i : ↥(torus (range ∘ horizontal 2) ∩ torus (range ∘ vertical 2))) :
    i = gridGenerators 2 1 ∨ i = gridGenerators 2 (Equiv.swap 0 1) := by
  obtain ⟨s, rfl⟩ := (gridGenerators 2).surjective i
  have hcase : ∀ s : Grid.State 2, s = 1 ∨ s = Equiv.swap 0 1 := by decide
  exact (hcase s).imp (congrArg _) (congrArg _)

/-- So one generator goes to the other one. -/
theorem polygonBoundary_square :
    polygonBoundary (range ∘ horizontal 2) (range ∘ vertical 2)
        (fun _ : Fin 1 => squareCentre 2 0 0) (Finsupp.single (gridGenerators 2 1) 1) =
      Finsupp.single (gridGenerators 2 (Equiv.swap 0 1)) 1 ∧
    polygonBoundary (range ∘ horizontal 2) (range ∘ vertical 2)
        (fun _ : Fin 1 => squareCentre 2 0 0)
        (Finsupp.single (gridGenerators 2 (Equiv.swap 0 1)) 1) = 0 := by
  have : Finite ↥(torus (range ∘ horizontal 2) ∩ torus (range ∘ vertical 2)) :=
    finite_torus_inter.to_subtype
  have hD : ∀ x y : Grid.State 2, polygonBoundary (range ∘ horizontal 2) (range ∘ vertical 2)
      (fun _ : Fin 1 => squareCentre 2 0 0) (Finsupp.single (gridGenerators 2 x) 1)
        (gridGenerators 2 y) = if x = 1 ∧ y = Equiv.swap 0 1 then 1 else 0 := fun x y => by
    rw [polygonBoundary_single_apply]
    refine (polygonCount_grid two_ne_zero (fun _ => (0, 0)) x y).trans ?_
    revert x y
    decide +kernel
  constructor <;> ext i <;> rcases gridGenerators_two_cases i with rfl | rfl <;> rw [hD]
  · exact (if_neg (by decide)).trans
      (Finsupp.single_eq_of_ne ((gridGenerators 2).injective.ne (by decide))).symm
  · exact (if_pos ⟨rfl, rfl⟩).trans Finsupp.single_eq_same.symm
  all_goals exact if_neg (by decide)

/-- And the homology vanishes. -/
theorem subsingleton_polygonHomology_square : Subsingleton
    (polygonHomology (range ∘ horizontal 2) (range ∘ vertical 2)
      fun _ : Fin 1 => squareCentre 2 0 0) :=
  subsingleton_of_pair ((gridGenerators 2).injective.ne (by decide)) gridGenerators_two_cases
    polygonBoundary_square.1 polygonBoundary_square.2

/-- With the basepoints at the `O`s of a grid diagram the differential is the one of its complex
`C̃`. -/
theorem polygonBoundary_grid (hn : n ≠ 0) (G : Grid.Diagram n) (x y : Grid.State n) :
    polygonBoundary (range ∘ horizontal n) (range ∘ vertical n) (whitePoint G)
        (Finsupp.single (gridGenerators n x) 1) (gridGenerators n y) =
      Published3.Grid.tildeDifferential G (Finsupp.single x 1) y := by
  have : Finite ↥(torus (range ∘ horizontal n) ∩ torus (range ∘ vertical n)) :=
    finite_torus_inter.to_subtype
  rw [polygonBoundary_single_apply]
  exact (polygonCount_grid hn (fun i => (i, G.O i)) x y).trans
    (GridConcordance.tildeDifferential_single_apply G x y).symm

end Grid

end Published3.HeegaardDiagram.PolygonComplexSanity

end
