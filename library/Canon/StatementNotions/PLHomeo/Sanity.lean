import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Canon.Lemmas.PiecewiseLinear.Cells
import Canon.StatementNotions.PLHomeo
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Tests for piecewise-linear homeomorphisms

* A homeomorphism from a finite simplicial complex is piecewise linear exactly when it is affine on
  the simplices of a subdivision.
* The unit interval has piecewise-linear homeomorphisms that are not affine.
* A square is piecewise linearly homeomorphic to a triangle.
* The square function is no piecewise-linear homeomorphism of the unit interval, and neither is a
  function with infinitely many corners that agrees with it at the powers of `1 / 2`.
* An arc of a parabola projects to an interval by an affine map, but it is not piecewise linearly
  homeomorphic to it.
-/

noncomputable section

namespace PLBlob.PLHomeoSanity

open Set Filter Topology Geometry LowDimensionalTopology.Tower

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-! ### The definition by subdivisions -/

/-- A homeomorphism from a compact set that is affine on each of finitely many closed convex sets is
piecewise linear, and so is its inverse. -/
theorem exists_plHomeo_of_convex_cover [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {P : Set V}
    {Q : Set W} (e : P ≃ₜ Q) (S : Finset (Set V)) (hS : P ⊆ ⋃ s ∈ S, s)
    (h : ∀ s ∈ S, Convex ℝ s ∧ s ⊆ P ∧ ∃ a : V →ᵃ[ℝ] W, ∀ x : P, (x : V) ∈ s → (e x : W) = a x) :
    ∃ e' : PLHomeo P Q, e'.toHomeomorph = e := by
  classical
  choose! a ha using fun s hs => (h s hs).2.2
  have hb (s) (hs : s ∈ S) : ∃ b : W →ᵃ[ℝ] V, ∀ x ∈ s, b (a s x) = x := by
    refine PiecewiseLinear.exists_affine_leftInverse (h s hs).1 (a s) fun x hx y hy hxy => ?_
    have hx' := (h s hs).2.1 hx
    have hy' := (h s hs).2.1 hy
    rw [← ha s hs ⟨x, hx'⟩ hx, ← ha s hs ⟨y, hy'⟩ hy] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  choose! b hb using hb
  refine ⟨⟨e, isPL_iff.2 ⟨e.continuous, fun _ => ⟨univ, univ_mem, S.image a, fun x _ => ?_⟩⟩,
    isPL_iff.2 ⟨e.symm.continuous, fun _ => ⟨univ, univ_mem, S.image b, fun y _ => ?_⟩⟩⟩, rfl⟩
  · obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 (hS x.2)
    exact ⟨a s, Finset.mem_image_of_mem a hs, ha s hs x hx⟩
  · obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 (hS (e.symm y).2)
    refine ⟨b s, Finset.mem_image_of_mem b hs, ?_⟩
    have h1 := ha s hs _ hx
    rw [e.apply_symm_apply] at h1
    rw [h1]
    exact (hb s hs _ hx).symm

/-- **Linear on the simplices of a subdivision**: a homeomorphism from the space of a finite
simplicial complex is piecewise linear exactly when it is affine on each simplex of some
subdivision of the complex. -/
theorem exists_plHomeo_iff [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {K : SimplicialComplex ℝ V} (hK : K.faces.Finite) {Q : Set W} (e : K.space ≃ₜ Q) :
    (∃ e' : PLHomeo K.space Q, e'.toHomeomorph = e) ↔
      ∃ L : SimplicialComplex ℝ V, L.faces.Finite ∧ L.space = K.space ∧
        (∀ s ∈ L.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V)) ∧
        ∀ s ∈ L.faces, ∃ a : V →ᵃ[ℝ] W,
          ∀ x : K.space, (x : V) ∈ convexHull ℝ (s : Set V) → (e x : W) = a x := by
  classical
  constructor
  · rintro ⟨e, rfl⟩
    have hc : IsCompact K.space :=
      hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
    have : CompactSpace K.space := isCompact_iff_compactSpace.1 hc
    choose u hu A hA using (isPL_iff.1 e.isPL).2
    obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover u hu
    let f : V → W := fun v => if h : v ∈ K.space then e ⟨v, h⟩ else 0
    have hf (x : K.space) : f x = e x := dif_pos x.2
    have hp : HasPiecesOn (t.biUnion A).card f K.space := by
      refine ⟨fun i => ((t.biUnion A).equivFin.symm i).1, fun x hx => ?_⟩
      obtain ⟨z, hz, hx'⟩ := mem_iUnion₂.1 (ht.ge (mem_univ (⟨x, hx⟩ : K.space)))
      obtain ⟨a, ha, h⟩ := hA z _ hx'
      exact ⟨(t.biUnion A).equivFin ⟨a, Finset.mem_biUnion.2 ⟨z, hz, ha⟩⟩, by
        simpa using (hf ⟨x, hx⟩).trans h⟩
    have hfc : ContinuousOn f K.space := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (map_continuous e)).congr fun x => (hf x).symm
    obtain ⟨φ, hφ⟩ := hp.exists_functions
    have := hK.fintype
    obtain ⟨d, hd⟩ := (hK.image Finset.card).bddAbove
    obtain ⟨T, -, hT, hglue, hun, hsub, -⟩ := exists_complex_of_hulls (d := d)
      (fun s : K.faces => s.1) (fun s => hd (mem_image_of_mem _ s.2)) φ
    have hun : K.space = ⋃ s ∈ T, convexHull ℝ (s : Set V) := by
      rw [← hun]
      exact biUnion_eq_iUnion _ _
    let L : SimplicialComplex ℝ V :=
      { faces := T
        indep := fun hs => (hT _ hs).2.2.1
        isRelLowerSet_faces := fun s hs => ⟨(hT s hs).1, fun u hu hne => (hT s hs).2.2.2.1 u hu hne⟩
        inter_subset_convexHull := fun hs ht => hglue _ hs _ ht }
    refine ⟨L, T.finite_toSet, hun.symm, fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨hne, -, hind, -⟩ := hT s hs
      have hw : ∑ _i : s, (s.card : ℝ)⁻¹ = 1 := by simp [hne.card_ne_zero]
      have hm := affineCombination_mem_convexHull (v := ((↑) : s → V)) (s := Finset.univ)
        (fun _ _ => by positivity) hw
      rw [Subtype.range_coe] at hm
      obtain ⟨t, ht, htm⟩ := SimplicialComplex.mem_space_iff.1
        (hun.symm.subset (mem_iUnion₂.2 ⟨s, hs, hm⟩))
      obtain ⟨s', hs', hst, hm'⟩ := hsub ⟨t, ht⟩ _ htm
      refine ⟨t, ht, (convexHull_mono fun v hv => ?_).trans hst⟩
      by_contra hv'
      have himg : (↑) '' {i : s | i.1 ∈ s'} = (s ∩ s' : Set V) := by
        ext
        simp [and_comm]
      have h := hind.eq_zero_of_affineCombination_mem_affineSpan hw
        (himg ▸ convexHull_subset_affineSpan _ (hglue s hs s' hs' ⟨hm, hm'⟩))
        (Finset.mem_univ ⟨v, hv⟩) hv'
      simp [hne.card_ne_zero] at h
    · obtain ⟨-, -, -, -, a, ha, hsign⟩ := hT s hs
      have hsX : convexHull ℝ (s : Set V) ⊆ K.space :=
        hun ▸ subset_iUnion₂_of_subset s hs subset_rfl
      obtain ⟨a, ha⟩ := exists_affine_of_signs hφ (convex_convexHull ℝ _) hsX (hfc.mono hsX)
        (subset_convexHull ℝ _ ha) fun x hx => (hsign x hx).1
      exact ⟨a, fun x hx => (hf x).symm.trans (ha hx)⟩
  · rintro ⟨L, hL, hLK, -, h⟩
    refine exists_plHomeo_of_convex_cover e
      (hL.toFinset.image fun s : Finset V => convexHull ℝ (s : Set V)) (fun x hx => ?_)
      fun s hs => ?_
    · rw [← hLK] at hx
      obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (hL.mem_toFinset.2 hs), hx⟩
    · obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hs
      have hs := hL.mem_toFinset.1 hs'
      exact ⟨convex_convexHull ℝ _, hLK ▸ SimplicialComplex.convexHull_subset_space hs, h s hs⟩

/-! ### Examples -/

/-- A continuous map given at every point by one of two affine maps is piecewise linear. -/
theorem isPL_of_two {P : Set V} {Q : Set W} {f : P → Q} (hf : Continuous f) (a b : V →ᵃ[ℝ] W)
    (h : ∀ x : P, (f x : W) = a x ∨ (f x : W) = b x) : IsPL f := by
  classical
  exact isPL_iff.2 ⟨hf, fun x => ⟨univ, univ_mem, {a, b}, fun y _ => by simpa using h y⟩⟩

/-- The interval is stretched twofold up to `1 / 3` and shrunk twofold from there on. -/
def bend : PLHomeo (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) where
  toFun x := ⟨min (2 * x) ((x + 1) / 2), le_min (by linarith [x.2.1]) (by linarith [x.2.1]),
    min_le_of_right_le (by linarith [x.2.2])⟩
  invFun y := ⟨max (y / 2) (2 * y - 1), le_max_of_le_left (by linarith [y.2.1]),
    max_le (by linarith [y.2.2]) (by linarith [y.2.2])⟩
  left_inv x := Subtype.ext (by
    show max (min (2 * (x : ℝ)) ((x + 1) / 2) / 2) (2 * min (2 * (x : ℝ)) ((x + 1) / 2) - 1) = x
    rcases le_total (2 * (x : ℝ)) ((x + 1) / 2) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring)
  right_inv y := Subtype.ext (by
    show min (2 * max ((y : ℝ) / 2) (2 * y - 1)) ((max ((y : ℝ) / 2) (2 * y - 1) + 1) / 2) = y
    rcases le_total ((y : ℝ) / 2) (2 * y - 1) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h, min_eq_left (by linarith)]; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
  isPL_toFun := isPL_of_two (by fun_prop) ((2 : ℝ) • AffineMap.id ℝ ℝ)
    ((2⁻¹ : ℝ) • (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ 1)) fun x => by
      rcases min_choice (2 * (x : ℝ)) ((x + 1) / 2) with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simp [h]; ring)
  isPL_invFun := isPL_of_two (by fun_prop) ((2⁻¹ : ℝ) • AffineMap.id ℝ ℝ)
    ((2 : ℝ) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1) fun x => by
      rcases max_choice ((x : ℝ) / 2) (2 * x - 1) with h | h
      · exact Or.inl (by simp [h]; ring)
      · exact Or.inr (by simp [h])

/-- Some piecewise-linear homeomorphism of the interval is not the restriction of an affine map. -/
theorem exists_not_affine : ∃ e : PLHomeo (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1),
    ¬∃ a : ℝ →ᵃ[ℝ] ℝ, ∀ x, (e x : ℝ) = a x := by
  refine ⟨bend, ?_⟩
  rintro ⟨a, ha⟩
  have h0 : min (2 * (0 : ℝ)) ((0 + 1) / 2) = a 0 := ha ⟨0, by norm_num⟩
  have h1 : min (2 * (1 : ℝ)) ((1 + 1) / 2) = a 1 := ha ⟨1, by norm_num⟩
  have h2 : min (2 * (2⁻¹ : ℝ)) ((2⁻¹ + 1) / 2) = a 2⁻¹ := ha ⟨2⁻¹, by norm_num⟩
  have h := a.apply_lineMap 0 1 2⁻¹
  rw [← h0, ← h1, AffineMap.lineMap_apply, AffineMap.lineMap_apply] at h
  norm_num at h h2
  linarith

/-- The triangle with vertices `(0, 0)`, `(1, 0)` and `(0, 1)`. -/
def triangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- The map `(x, y) ↦ (x + c y, y + c y)`. -/
def shearSnd (c : ℝ) : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
  (((LinearMap.fst ℝ ℝ ℝ + c • LinearMap.snd ℝ ℝ ℝ).prod
    (LinearMap.snd ℝ ℝ ℝ + c • LinearMap.snd ℝ ℝ ℝ))).toAffineMap

/-- The map `(x, y) ↦ (x + c x, y + c x)`. -/
def shearFst (c : ℝ) : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
  (((LinearMap.fst ℝ ℝ ℝ + c • LinearMap.fst ℝ ℝ ℝ).prod
    (LinearMap.snd ℝ ℝ ℝ + c • LinearMap.fst ℝ ℝ ℝ))).toAffineMap

/-- Adding a multiple of the smaller coordinate to both coordinates is piecewise linear. -/
theorem add_min_eq (c : ℝ) (p : ℝ × ℝ) :
    (p.1 + c * min p.1 p.2, p.2 + c * min p.1 p.2) = shearFst c p ∨
      (p.1 + c * min p.1 p.2, p.2 + c * min p.1 p.2) = shearSnd c p := by
  rcases min_choice p.1 p.2 with h | h <;> rw [h]
  exacts [Or.inl rfl, Or.inr rfl]

/-- The square is folded onto the triangle: its corner `(1, 1)` is pushed to the middle of the
opposite side. -/
def squareToTriangle : PLHomeo (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) triangle where
  toFun p := ⟨(p.1.1 + -2⁻¹ * min p.1.1 p.1.2, p.1.2 + -2⁻¹ * min p.1.1 p.1.2), by
    obtain ⟨⟨x, y⟩, ⟨hx, hx'⟩, hy, hy'⟩ := p
    refine ⟨?_, ?_, ?_⟩ <;> simp only at * <;> rcases min_cases x y with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rw [h] <;> linarith⟩
  invFun q := ⟨(q.1.1 + 1 * min q.1.1 q.1.2, q.1.2 + 1 * min q.1.1 q.1.2), by
    obtain ⟨⟨x, y⟩, hx, hy, hxy⟩ := q
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only at * <;> rcases min_cases x y with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rw [h] <;> linarith⟩
  left_inv p := Subtype.ext (by
    obtain ⟨⟨x, y⟩, -⟩ := p
    simp only [Prod.mk.injEq]
    rw [min_add_add_right]
    constructor <;> ring)
  right_inv q := Subtype.ext (by
    obtain ⟨⟨x, y⟩, -⟩ := q
    simp only [Prod.mk.injEq]
    rw [min_add_add_right]
    constructor <;> ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
  isPL_toFun := isPL_of_two (by fun_prop) _ _ fun p => add_min_eq _ p.1
  isPL_invFun := isPL_of_two (by fun_prop) _ _ fun p => add_min_eq _ p.1

/-- Near a limit of a sequence a selection among finitely many affine maps agrees with one of them
at infinitely many members of the sequence. -/
theorem exists_infinite_piece {P : Set V} {f : P → W} {x : P}
    (hf : PL.IsAffineSelectionAt (Subtype.val : P → V) f x) {s : ℕ → P}
    (hs : Tendsto s atTop (𝓝 x)) : ∃ a : V →ᵃ[ℝ] W, {k | f (s k) = a (s k)}.Infinite := by
  obtain ⟨u, hu, A, hA⟩ := hf
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs hu)
  by_contra! h
  refine (Ici_infinite N) ((A.finite_toSet.biUnion fun a _ => h a).subset fun k hk => ?_)
  obtain ⟨a, ha, hk⟩ := hA _ (hN k hk)
  exact mem_biUnion ha hk

/-- An infinite set contains three different numbers. -/
theorem exists_three {I : Set ℕ} (hI : I.Infinite) :
    ∃ i ∈ I, ∃ j ∈ I, ∃ k ∈ I, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨t, ht, h3⟩ := hI.exists_subset_card_eq 3
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 h3
  exact ⟨i, ht (by simp), j, ht (by simp), k, ht (by simp), hij, hik, hjk⟩

/-- An affine map of the line is determined by two values. -/
theorem affine_apply (a : ℝ →ᵃ[ℝ] W) (t : ℝ) : a t = t • (a 1 - a 0) + a 0 := by
  have h := a.apply_lineMap 0 1 t
  rwa [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub, vadd_eq_add,
    vadd_eq_add, sub_zero, smul_eq_mul, mul_one, add_zero] at h

/-- A line meets a parabola in at most two points. -/
theorem eq_of_sq_eq {m b x y z : ℝ} (hx : x ^ 2 = x * m + b) (hy : y ^ 2 = y * m + b)
    (hz : z ^ 2 = z * m + b) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  have h1 : x + y = m := mul_left_cancel₀ (sub_ne_zero.2 hxy) (by linarith)
  have h2 : x + z = m := mul_left_cancel₀ (sub_ne_zero.2 hxz) (by linarith)
  linarith

/-- A piecewise-linear homeomorphism of the interval does not square the powers of `1 / 2`.  So
neither the square function is one, nor the function with infinitely many corners that joins its
values at these points by segments. -/
theorem exists_pow_ne (e : PLHomeo (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) :
    ∃ k : ℕ, (e ⟨2⁻¹ ^ k, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩ : ℝ) ≠
      (2⁻¹ ^ k) ^ 2 := by
  by_contra! h
  let s : ℕ → Icc (0 : ℝ) 1 :=
    fun k => ⟨2⁻¹ ^ k, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hs : Tendsto s atTop (𝓝 ⟨0, by norm_num⟩) :=
    tendsto_subtype_rng.2 (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨a, ha⟩ := exists_infinite_piece ((isPL_iff.1 e.isPL).2 _) hs
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := exists_three ha
  have hinj : Function.Injective fun k : ℕ => (2⁻¹ : ℝ) ^ k :=
    pow_right_injective₀ (by norm_num) (by norm_num)
  have key : ∀ l ∈ {k | (e (s k) : ℝ) = a (s k)},
      ((2⁻¹ : ℝ) ^ l) ^ 2 = 2⁻¹ ^ l * (a 1 - a 0) + a 0 := fun l hl => by
    rw [← h l]
    exact hl.trans (affine_apply a _)
  exact hjk (hinj (eq_of_sq_eq (key i hi) (key j hj) (key k hk) (hinj.ne hij) (hinj.ne hik)))

/-- An arc of a parabola. -/
def parabola : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = p.1 ^ 2}

/-- The parabola projects piecewise linearly and homeomorphically to the interval. -/
theorem exists_isPL_parabola : ∃ e : parabola ≃ₜ Icc (0 : ℝ) 1, IsPL e := by
  refine ⟨⟨⟨fun p => ⟨p.1.1, p.2.1⟩, fun t => ⟨(t, t ^ 2), t.2, rfl⟩, fun p => ?_, fun t => rfl⟩,
    by fun_prop, by fun_prop⟩, isPL_of_affine (by fun_prop) (LinearMap.fst ℝ ℝ ℝ).toAffineMap
      fun p => rfl⟩
  exact Subtype.ext (Prod.ext rfl p.2.2.symm)

/-- No piecewise-linear map embeds the interval in the parabola. -/
theorem not_injective_parabola {f : Icc (0 : ℝ) 1 → parabola} (hf : IsPL f) :
    ¬Function.Injective f := by
  intro hfi
  let s : ℕ → Icc (0 : ℝ) 1 :=
    fun k => ⟨2⁻¹ ^ k, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hs : Tendsto s atTop (𝓝 ⟨0, by norm_num⟩) :=
    tendsto_subtype_rng.2 (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨a, ha⟩ := exists_infinite_piece ((isPL_iff.1 hf).2 _) hs
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := exists_three ha
  have hinj : Function.Injective fun k : ℕ => (f (s k)).1.1 := fun k l h => by
    have h' : f (s k) = f (s l) := Subtype.ext (Prod.ext h (by
      rw [(f (s k)).2.2, (f (s l)).2.2]
      exact congrArg (· ^ 2) h))
    exact pow_right_injective₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      (congrArg Subtype.val (hfi h'))
  have key : ∀ l ∈ {k | (f (s k) : ℝ × ℝ) = a (s k)},
      (f (s l)).1.1 = s l * (a 1 - a 0).1 + (a 0).1 ∧
        (f (s l)).1.1 ^ 2 = s l * (a 1 - a 0).2 + (a 0).2 := fun l hl => by
    have h := (hl : (f (s l) : ℝ × ℝ) = a (s l)).trans (affine_apply a _)
    exact ⟨congrArg Prod.fst h, (f (s l)).2.2.symm.trans (congrArg Prod.snd h)⟩
  have hm : (a 1 - a 0).1 ≠ 0 := fun h0 => hinj.ne hij (by
    show (f (s i)).1.1 = (f (s j)).1.1
    rw [(key i hi).1, (key j hj).1, h0, mul_zero, mul_zero])
  have key' : ∀ l ∈ {k | (f (s k) : ℝ × ℝ) = a (s k)},
      (f (s l)).1.1 ^ 2 = (f (s l)).1.1 * ((a 1 - a 0).2 / (a 1 - a 0).1) +
        ((a 0).2 - (a 0).1 * ((a 1 - a 0).2 / (a 1 - a 0).1)) := fun l hl => by
    rw [(key l hl).2, (key l hl).1]
    field_simp
    ring
  exact hjk (hinj (eq_of_sq_eq (key' i hi) (key' j hj) (key' k hk) (hinj.ne hij) (hinj.ne hik)))

/-- The parabola is not piecewise linearly homeomorphic to the interval. -/
theorem isEmpty_parabola : IsEmpty (PLHomeo parabola (Icc (0 : ℝ) 1)) :=
  ⟨fun e => not_injective_parabola e.symm.isPL (EquivLike.injective e.symm)⟩

end PLBlob.PLHomeoSanity

end
