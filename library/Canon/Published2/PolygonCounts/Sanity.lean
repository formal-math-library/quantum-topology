/-
Tests for the weighted counts of holomorphic polygons.
-/
import Canon.Lemmas.Links2.WhitneyPolygon.HolomorphicRectangle
import Canon.Published2.MinusMatrix
import Canon.Published2.PolygonCounts
import Canon.Published2.WeightedCounts
import Canon.Published2.WhitneyPolygon.Holomorphic.Sanity
import Canon.Published2.WhitneyPolygon.Index.Sanity
import Canon.Published2.WhitneyPolygon.Moduli.Sanity

/-!
# Tests for the counts of polygons

* The weight of a class with the multiplicities `n_1, …, n_k` is `U_1^{n_1} ⋯ U_k^{n_k}`, and a
  class has one exponent at most.
* For two sides the exponents are those of disks.  For three sides the exponents, the weights and
  the counts are those of triangles.
* The rectangle in the plane, with sides on the four lines, carries one rigid polygon, wherever the
  fourth vertex of the class is.  It is counted with the product of the variables of the basepoints
  inside.
* Constant polygons between lines that turn counterclockwise are rigid for three sides only.
* The count is the sum of the weights of the rigid polygons.  For zeros it is the number modulo two
  of those that avoid the basepoints.
-/

namespace Published2.PolygonCountsSanity

open Complex Metric Set

open HeegaardFloer HeegaardFloer.ModelDisk PolygonCounts WhitneyPolygon

open FloerAnalysis (TriangleClass IsTriangleIndex IsWhitneyTriangle)

open FloerAnalysis.TriangleModel (single pt symDisk)

open FloerAnalysis.QuarterDisc (complexFamily)

open scoped ContDiff Manifold Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d k m : ℕ} {R : Type*}
  [CommSemiring R] {w : Fin k → S} {U : Fin k → R} {P : PolygonVertices m}

/-! ### Weights -/

section Weights

variable {T : Fin (m + 1) → Set (SymmetricProductSpace S d)} {x : Fin m → SymmetricProductSpace S d}
  {y : SymmetricProductSpace S d} {φ : PolygonClass P T x y}

/-- A class has one exponent at most. -/
theorem exponent_unique {n n' : Fin k →₀ ℕ} (h : IsExponent w φ n) (h' : IsExponent w φ n') :
    n = n' :=
  Finsupp.ext fun i => by exact_mod_cast (h' i _).1 ((h i _).2 rfl)

/-- The weight of a class with the exponent `n`. -/
theorem weight_eq {n : Fin k →₀ ℕ} (h : IsExponent w φ n) : weight w U φ = ∏ i, U i ^ n i := by
  have h' : ∃ n, IsExponent w φ n := ⟨n, h⟩
  rw [weight, dif_pos h', exponent_unique h'.choose_spec h]

/-- A class with a negative multiplicity at a basepoint has weight zero. -/
theorem weight_eq_zero {i : Fin k} {μ : ℤ} (hμ : μ < 0) (h : IsPolygonMultiplicity (w i) φ μ) :
    weight w U φ = 0 := by
  refine dif_neg ?_
  rintro ⟨n, hn⟩
  have := (hn i μ).1 h
  omega

end Weights

variable [RiemannSurface S] [Nonempty S]

/-! ### Sums over polygons -/

section Sums

variable {c : Fin (m + 1) → Fin d → Set S} {J : PolygonVertices m → ℂ →
    ∀ p : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
  {x : Fin m → SymmetricProductSpace S d} {y : SymmetricProductSpace S d} [Algebra (ZMod 2) R]

/-- When there are finitely many rigid polygons, their count is the sum of their weights. -/
theorem count_eq_sum (hfin : (rigidPolygons P c J x y).Finite) :
    count P c w U J x y = ∑ q ∈ hfin.toFinset, weight w U q.1 := by
  classical
  have hcard (φ : PolygonClass P (fun j => torus (c j)) x y) :
      {q | (φ, q) ∈ rigidPolygons P c J x y}.ncard = (hfin.toFinset.filter (·.1 = φ)).card := by
    rw [← ncard_coe_finset, ← ncard_image_of_injective _ (Prod.mk_right_injective φ)]
    congr 1
    ext ⟨ψ, q⟩
    simp only [mem_image, Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq, Prod.mk.injEq]
    exact ⟨fun ⟨q, hq, e, e'⟩ => e ▸ e' ▸ ⟨hq, rfl⟩, fun ⟨hq, e⟩ => ⟨q, e ▸ hq, e.symm, rfl⟩⟩
  rw [count, finsum_eq_sum_of_support_subset (s := hfin.toFinset.image Prod.fst),
    ← Finset.sum_fiberwise_of_maps_to fun q hq => Finset.mem_image_of_mem Prod.fst hq]
  · refine Finset.sum_congr rfl fun φ _ => ?_
    rw [hcard, Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2],
      Finset.sum_const, Nat.cast_smul_eq_nsmul]
  · intro φ hφ
    rw [Function.mem_support, hcard] at hφ
    obtain ⟨q, hq⟩ : (hfin.toFinset.filter (·.1 = φ)).Nonempty := by
      rw [← Finset.card_pos]
      exact Nat.pos_of_ne_zero fun h => hφ (by rw [h, Nat.cast_zero, zero_smul])
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨q, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩)

/-- For zeros the count is the number modulo two of the rigid polygons that avoid the basepoints. -/
theorem count_zero (hfin : (rigidPolygons P c J x y).Finite) :
    count P c w (0 : Fin k → ZMod 2) J x y =
      {q ∈ rigidPolygons P c J x y | IsExponent w q.1 0}.ncard := by
  classical
  have key (φ : PolygonClass P (fun j => torus (c j)) x y) :
      weight w (0 : Fin k → ZMod 2) φ = if IsExponent w φ 0 then 1 else 0 := by
    split_ifs with h
    · simp [weight_eq h]
    · by_cases h' : ∃ n, IsExponent w φ n
      · obtain ⟨n, hn⟩ := h'
        obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
          by_contra h0
          exact h (Finsupp.ext (f := n) (g := 0) (fun i => not_not.1 fun hi => h0 ⟨i, hi⟩) ▸ hn)
        rw [weight_eq hn]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
      · exact dif_neg h'
  rw [count_eq_sum hfin, Finset.sum_congr rfl fun q _ => key q.1, Finset.sum_boole,
    ← ncard_coe_finset]
  congr 2
  ext q
  simp

end Sums

/-! ### Disks and triangles -/

/-- For two sides the exponents are those of disks. -/
theorem isExponent_disk_iff {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (h : IsWhitneyPolygon diskVertices (fun j => torus (![a, b] j)) ![x] y u)
    (h' : IsWhitneyDisk (torus a) (torus b) x y u) {n : Fin k →₀ ℕ} :
    IsExponent w (Quot.mk _ ⟨u, h⟩ : PolygonClass _ _ _ _) n ↔ MinusMatrix.IsExponent a b w
      (Quot.mk _ ⟨u, h'⟩ : WhitneyClass (torus a) (torus b) x y) fun i => n i :=
  forall₂_congr fun i μ =>
    iff_congr ((PolygonIndexSanity.polygonClass_disk_iff h h').2 (w i) μ) Iff.rfl

section Triangles

variable {a b c : Fin d → Set S} {x y v : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  (h : IsWhitneyPolygon triangleVertices (fun j => torus (![a, b, c] j)) ![x, y] v u)
  (h' : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u)

/-- For three sides the exponents are those of triangles. -/
theorem isExponent_triangle_iff {n : Fin k →₀ ℕ} :
    IsExponent w (Quot.mk _ ⟨u, h⟩ : PolygonClass _ _ _ _) n ↔ WeightedCounts.IsTriangleExponent w
      (Quot.mk _ ⟨u, h'⟩ : TriangleClass (torus a) (torus b) (torus c) x y v) n :=
  forall₂_congr fun i μ =>
    iff_congr ((PolygonIndexSanity.polygonClass_triangle_iff h h').2 (w i) μ) Iff.rfl

/-- For three sides the weights are those of triangles. -/
theorem weight_triangle :
    weight w U (Quot.mk _ ⟨u, h⟩ : PolygonClass _ _ _ _) = WeightedCounts.triangleWeight w U
      (Quot.mk _ ⟨u, h'⟩ : TriangleClass (torus a) (torus b) (torus c) x y v) := by
  have key {E E' : (Fin k →₀ ℕ) → Prop} [Decidable (∃ n, E n)] [Decidable (∃ n, E' n)]
      (e : ∀ n, E n ↔ E' n) : (if h : ∃ n, E n then ∏ i, U i ^ h.choose i else 0) =
        if h : ∃ n, E' n then ∏ i, U i ^ h.choose i else 0 := by
    obtain rfl : E = E' := funext fun n => propext (e n)
    congr
  classical exact key fun n => isExponent_triangle_iff h h'

open FloerAnalysis (triangleModuli puncturedTriangle) in
/-- For three sides the count is that of triangles, if the holomorphic triangles are smooth up to
the sides.  Here `J` is a family of almost complex structures. -/
theorem count_triangle [Algebra (ZMod 2) R] {J : ℂ → ∀ p : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    (hJ' : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : SymmetricProductSpace S d)
      (q : TangentSpace 𝓘(ℝ, Fin d → ℂ) p), J z p (J z p q) = -q)
    (hJ : ∀ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ,
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) puncturedTriangle) :
    count triangleVertices ![a, b, c] w U (fun _ => J) ![x, y] v =
      WeightedCounts.triangleCount a b c w U J x y v := by
  classical
  have hr (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :=
    PolygonIndexSanity.isWhitneyPolygon_tori_triangle_iff (a := a) (b := b) (c := c) (x := x)
      (y := y) (v := v) (u := u)
  have hT : (fun j => torus (![a, b, c] j)) = ![torus a, torus b, torus c] :=
    funext fun j => by fin_cases j <;> rfl
  let e : PolygonClass triangleVertices (fun j => torus (![a, b, c] j)) ![x, y] v ≃
      TriangleClass (torus a) (torus b) (torus c) x y v :=
    Quot.congr (Equiv.subtypeEquivRight hr) fun u u' =>
      iff_of_eq (congrArg (ContinuousMap.HomotopicWith u.1 u'.1) (funext fun u => propext (hr u)))
  refine finsum_eq_of_bijective e e.bijective fun φ => ?_
  have hi (μ : ℤ) : IsPolygonIndex ![a, b, c] φ μ ↔ IsTriangleIndex a b c (e φ) μ := by
    obtain ⟨⟨u, h⟩, rfl⟩ := Quot.exists_rep φ
    exact (PolygonIndexSanity.polygonClass_triangle_iff h ((hr u).1 h)).1 μ
  have hw : weight w U φ = WeightedCounts.triangleWeight w U (e φ) := by
    obtain ⟨⟨u, h⟩, rfl⟩ := Quot.exists_rep φ
    exact weight_triangle h ((hr u).1 h)
  rw [hw, finsum_eq_if]
  split_ifs with hμ
  · congr 2
    rw [← ncard_image_of_injective (triangleModuli 𝓘(ℝ, Fin d → ℂ) J (e φ))
      (Prod.mk_right_injective triangleVertices)]
    congr 1
    ext ⟨Q, u'⟩
    have hμ' (μ : ℤ) : IsPolygonIndex ![a, b, c] φ μ ↔ μ = 2 - (2 : ℕ) := (hi μ).trans (hμ μ)
    refine (and_iff_right hμ').trans ((PolygonModuliSanity.mem_polygonModuli_iff le_rfl _).trans ?_)
    constructor
    · rintro ⟨rfl, hu', -, rfl⟩
      rw [hT, HolomorphicPolygonSanity.isHolomorphicPolygon_triangle_iff hJ'] at hu'
      obtain ⟨⟨ψ, h1, -, h2⟩, -⟩ := hu'
      exact ⟨u', ⟨h1, rfl, h2⟩, rfl⟩
    · rintro ⟨u', hu', he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      refine ⟨rfl, ?_, (hr u').2 hu'.1, e.injective hu'.2.1⟩
      rw [hT, HolomorphicPolygonSanity.isHolomorphicPolygon_triangle_iff hJ']
      exact ⟨⟨_, hu'⟩, hJ _ _ hu'⟩
  · have h0 : {q | (φ, q) ∈ rigidPolygons triangleVertices ![a, b, c] (fun _ => J) ![x, y] v} = ∅ :=
      eq_empty_of_forall_notMem fun q hq => hμ fun μ => (hi μ).symm.trans (hq.1 μ)
    rw [h0, ncard_empty, Nat.cast_zero, zero_smul]

end Triangles

/-! ### The rectangle -/

section Rectangle

variable {θ : ℝ} {hθ : θ ∈ Ioo (-π) (-(π / 2))}

/-- The rectangle with the corners `2`, `2 - i`, `-i` and `0` carries exactly one rigid holomorphic
polygon on the lines through its sides.  The first three vertices are `-1`, `i` and `-i`, and the
fourth vertex of the class may be anywhere between `-i` and `-1`. -/
theorem existsUnique_rigidPolygon :
    ∃! q, q ∈ rigidPolygons (rectangleVertices θ hθ) (fun j => single (rectangleSides j))
      (fun _ => complexFamily) (fun i => pt (rectangleCorners i)) (pt 2) := by
  have hsub := subsingleton_polygonClass (P := rectangleVertices θ hθ)
    convex_rectangleSides rectangleCorners 2
  obtain ⟨v, hv, -⟩ := exists_polygon_eqOn
    isWhitneyPolygon_rectangleDisk (rectangleVertices θ hθ) zero_lt_one
  let φ : RectangleClass θ hθ :=
    Quot.mk _ ⟨symDisk v, isWhitneyPolygon_symDisk_iff.2 hv⟩
  have hφ := polygonModuli_rectangle φ
  refine ⟨(φ, conformalVertices, symDisk rectangleDisk),
    ⟨fun μ => (isPolygonIndex_rectangle φ μ).trans (by norm_num),
      hφ.symm ▸ mem_singleton _⟩, ?_⟩
  rintro ⟨ψ, q⟩ ⟨-, hq⟩
  obtain rfl : ψ = φ := hsub.elim _ _
  exact Prod.ext rfl (hφ.subset hq)

/-- The rectangle is counted with the variables of the basepoints inside it. -/
theorem count_rectangle [Algebra (ZMod 2) R] {w : Fin k → ℂ}
    (hw : ∀ i j, w i ∉ rectangleSides j)
    [∀ i, Decidable (w i ∈ Ioo (0 : ℝ) 2 ×ℂ Ioo (-1 : ℝ) 0)] :
    count (rectangleVertices θ hθ) (fun j => single (rectangleSides j)) w U (fun _ => complexFamily)
      (fun i => pt (rectangleCorners i)) (pt 2) =
        ∏ i, if w i ∈ Ioo (0 : ℝ) 2 ×ℂ Ioo (-1 : ℝ) 0 then U i else 1 := by
  obtain ⟨⟨φ, q⟩, hq, hu⟩ := existsUnique_rigidPolygon (θ := θ) (hθ := hθ)
  have h1 := eq_singleton_iff_unique_mem.2 ⟨hq, hu⟩
  have hfin := finite_singleton (φ, q)
  rw [← h1] at hfin
  have hn : IsExponent w φ (Finsupp.equivFunOnFinite.symm fun i =>
      if w i ∈ Ioo (0 : ℝ) 2 ×ℂ Ioo (-1 : ℝ) 0 then 1 else 0) := fun i μ =>
    (isPolygonMultiplicity_rectangle φ (hw i) μ).trans (by simp)
  rw [count_eq_sum hfin, show hfin.toFinset = {(φ, q)} by ext p; simp [h1], Finset.sum_singleton,
    weight_eq hn]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, pow_ite, pow_one, pow_zero]

end Rectangle

/-! ### Constant polygons -/

/-- Let lines through a point turn counterclockwise, by less than half a turn in all.  The constant
polygon at the point is rigid for three sides only. -/
theorem const_mem_rigidPolygons_iff {α : Fin (m + 1) → ℝ} (hα : StrictMono α)
    (hα' : α (Fin.last m) < α 0 + π) (hm : m ≠ 0) :
    (∃ φ, (φ, P, .const _ (pt 0)) ∈ rigidPolygons P (fun j => single (line 0 (α j)))
      (fun _ => complexFamily) (fun _ => pt 0) (pt 0)) ↔ m = 2 := by
  have hi (φ : PolygonClass P (fun j => torus (single (line 0 (α j)))) (fun _ => pt 0) (pt 0))
      (μ : ℤ) : IsPolygonIndex (fun j => single (line 0 (α j))) φ μ ↔ μ = 0 := by
    have key {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)}
        (hU : IsWhitneyPolygon P (fun j => torus (single (line 0 (α j)))) (fun _ => pt 0) (pt 0) U)
        (μ : ℤ) : HasPolygonIndex SymmetricProductSpace.mk P (fun j => single (line 0 (α j)))
          (fun _ => pt 0) (pt 0) U μ ↔ μ = 0 := by
      obtain ⟨u, rfl⟩ := FloerAnalysis.TriangleModel.exists_eq_symDisk U
      exact hasPolygonIndex_symDisk_iff.trans (PolygonIndexSanity.hasPolygonIndex_fan_iff
        (isWhitneyPolygon_symDisk_iff.1 hU) hα hα' hm)
    obtain ⟨⟨U, hU⟩, rfl⟩ := Quot.exists_rep φ
    exact ⟨fun ⟨U', hU', _, h⟩ => (key hU' μ).1 h, fun h => ⟨U, hU, rfl, (key hU μ).2 h⟩⟩
  constructor
  · rintro ⟨φ, h, -⟩
    have := (h 0).1 ((hi φ 0).2 rfl)
    omega
  · rintro rfl
    have hJ (z : ℂ) (q : SymmetricProductSpace ℂ 1) (v : TangentSpace 𝓘(ℝ, Fin 1 → ℂ) q) :
        complexFamily z q (complexFamily z q v) = -v := by
      change Complex.I • Complex.I • (show Fin 1 → ℂ from v) = -(show Fin 1 → ℂ from v)
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have hc := (HolomorphicPolygonSanity.isHolomorphicPolygon_const_iff (I := 𝓘(ℝ, Fin 1 → ℂ))
      (J := complexFamily) (P := P) (T := fun j => torus (single (line 0 (α j)))) (p := pt 0)
      fun j => (FloerAnalysis.TriangleModel.mk_mem_torus_single_iff _).2 ⟨0, by simp⟩).2
      fun z _ => hJ z
    exact ⟨Quot.mk _ ⟨_, hc.1⟩, hi _, (PolygonModuliSanity.mem_polygonModuli_iff le_rfl _).2
      ⟨rfl, hc, hc.1, rfl⟩⟩

end Published2.PolygonCountsSanity
