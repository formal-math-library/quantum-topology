/-
Tests for `TopCat.canonicalBundle`.
-/
import Canon.Topology.CanonicalBundle
import Canon.Topology.GrassmannianOfFrames.Sanity
import Canon.Lemmas.Algebra.IdempotentPair
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the canonical vector bundle `γⁿ(ℝ^{n+k})`

* The total space: its points are the pairs of a plane `X` and a vector of `X`, and its
  topology is that of a closed subspace of the product `Gr(n, n + k) × ℝ^{n+k}`; it is a
  Hausdorff space.
* The projection is continuous and onto, the zero section and the multiplication by scalars
  are continuous, and the fibre over `X` is a copy of the vector space `X`, a closed subspace
  homeomorphic to `ℝⁿ`.
* The vector space structure of the fibres: `t₁ ⟨X, x₁⟩ + t₂ ⟨X, x₂⟩ = ⟨X, t₁ x₁ + t₂ x₂⟩`,
  and the fibre over `X` is isomorphic to `X`, of dimension `n`.
* Values: `γ⁰(ℝ^k)` is a point, and `γⁿ(ℝⁿ)` is `ℝⁿ`, a bundle over a point.
* The canonical line bundle `γ¹(ℝ^{1+k})`: the fibre over the line through `v` consists of the
  multiples of `v`.  Over the circle `Gr(1, 2)` it is the Möbius bundle: every continuous
  section of it vanishes somewhere.
* Local triviality: near a plane `X₀` the bundle is the product of the base with `X₀`, by the
  orthogonal projection of the fibres onto `X₀`.
* The link with `Grassmannian.Tautological`, the family of the subspaces of rank `n` of a real
  vector space.
-/

namespace TopCat.canonicalBundle.Sanity

open TopCat TopCat.canonicalBundle TopCat.grassmannian.Sanity Bundle Module Set

/-! ### The projection -/

/-- **The projection.** The bundle sends the point `⟨X, x⟩` to the plane `X`. -/
theorem canonicalBundle_mk {n k : ℕ} (X : grassmannian n k) (x : X.1) :
    (canonicalBundle n k).1 (mk X x) = X :=
  rfl

/-- The vector of the point `⟨X, x⟩` is `x`. -/
theorem vec_mk {n k : ℕ} (X : grassmannian n k) (x : X.1) : vec (mk X x) = x :=
  rfl

/-- The inclusion in the product sends a point to its plane, the value of the projection, and
its vector. -/
theorem incl_apply {n k : ℕ} (p : Space n k) : incl p = ((canonicalBundle n k).1 p, vec p) :=
  rfl

/-- The vector of a point lies in its plane. -/
theorem vec_mem {n k : ℕ} (p : Space n k) : vec p ∈ ((canonicalBundle n k).1 p).1 :=
  (TotalSpace.snd p).2

/-! ### The total space -/

/-- **The points.** The points of the total space are the pairs `(X, x)` of a plane `X` and a
vector `x` of `ℝ^{n+k}` that lies in `X`. -/
theorem range_incl (n k : ℕ) :
    range (incl : Space n k → _) = {q | q.2 ∈ q.1.1} := by
  ext ⟨X, x⟩
  constructor
  · rintro ⟨p, hp⟩
    simp only [incl, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact (TotalSpace.snd p).2
  · intro hx
    exact ⟨mk X ⟨x, hx⟩, rfl⟩

/-- A point of the total space is determined by its plane and its vector. -/
theorem injective_incl (n k : ℕ) :
    Function.Injective (incl : Space n k → _) := by
  rintro ⟨X, x⟩ ⟨Y, y⟩ h
  simp only [incl, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have h3 : x = y := Subtype.ext h2
  rw [h3]

/-- **The topology.** The total space is a closed subspace of the product
`Gr(n, n + k) × ℝ^{n+k}`. -/
theorem isClosedEmbedding_incl (n k : ℕ) :
    Topology.IsClosedEmbedding (incl : Space n k → _) := by
  refine ⟨⟨⟨rfl⟩, injective_incl n k⟩, ?_⟩
  rw [range_incl]
  have h1 : {q : grassmannian n k × EuclideanSpace ℝ (Fin (n + k)) | q.2 ∈ q.1.1} =
      {q | (ofPlane n k q.1).1 q.2 = q.2} := by
    ext q
    exact Submodule.starProjection_eq_self_iff.symm
  rw [h1]
  exact isClosed_eq ((continuous_subtype_val.comp ((continuous_ofPlane n k).comp
    continuous_fst)).clm_apply continuous_snd) continuous_snd

/-- The Grassmannian is a Hausdorff space. -/
theorem t2Space_grassmannian (n k : ℕ) : T2Space (grassmannian n k) := by
  obtain ⟨h, -⟩ := exists_homeomorph_realGrassmannian n k
  exact h.symm.t2Space

/-- The total space is a Hausdorff space. -/
theorem t2Space (n k : ℕ) : T2Space (Space n k) := by
  have := t2Space_grassmannian n k
  exact (isClosedEmbedding_incl n k).isEmbedding.t2Space

/-- The vector of a point of the total space depends continuously on the point. -/
theorem continuous_vec (n k : ℕ) : Continuous (vec : Space n k → _) :=
  _root_.continuous_snd.comp (isClosedEmbedding_incl n k).continuous

/-! ### The projection and the fibres -/

/-- The zero section `X ↦ (X, 0)` is continuous. -/
theorem continuous_zeroSection (n k : ℕ) :
    Continuous fun X : grassmannian n k => mk X 0 :=
  (isClosedEmbedding_incl n k).isInducing.continuous_iff.2
    (show Continuous fun X : grassmannian n k => (X, (0 : EuclideanSpace ℝ (Fin (n + k)))) from
      continuous_id.prodMk continuous_const)

/-- The projection is onto. -/
theorem surjective (n k : ℕ) : Function.Surjective (canonicalBundle n k).1 :=
  fun X => ⟨mk X 0, rfl⟩

/-- **The vector space structure of the fibres.** In the vector space `π⁻¹(X)` of the bundle,
the linear combination `t₁ ⟨X, x₁⟩ + t₂ ⟨X, x₂⟩` of two points of the fibre over `X` is the
point `⟨X, t₁ x₁ + t₂ x₂⟩`. -/
theorem smul_add_smul (n k : ℕ) (X : grassmannian n k) (t₁ t₂ : ℝ) (x₁ x₂ : X.1) :
    letI := ((canonicalBundle n k).2 X).1
    letI := ((canonicalBundle n k).2 X).2
    t₁ • (⟨mk X x₁, rfl⟩ : {p // (canonicalBundle n k).1 p = X}) + t₂ • ⟨mk X x₂, rfl⟩ =
      ⟨mk X (t₁ • x₁ + t₂ • x₂), rfl⟩ :=
  rfl

/-- The zero vector of the fibre over `X` is the point `⟨X, 0⟩` of the zero section. -/
theorem zero_eq (n k : ℕ) (X : grassmannian n k) :
    letI := ((canonicalBundle n k).2 X).1
    (0 : {p // (canonicalBundle n k).1 p = X}) = ⟨mk X 0, rfl⟩ :=
  rfl

/-- **The fibre is the vector space `X`.** The fibre over `X`, with its structure of a vector
space, is isomorphic to the subspace `X` of `ℝ^{n+k}` by a linear map that sends the point
`⟨X, x⟩` to the vector `x`. -/
theorem exists_linearEquiv_fibre (n k : ℕ) (X : grassmannian n k) :
    letI := ((canonicalBundle n k).2 X).1
    letI := ((canonicalBundle n k).2 X).2
    ∃ e : {p // (canonicalBundle n k).1 p = X} ≃ₗ[ℝ] X.1, ∀ x : X.1, e ⟨mk X x, rfl⟩ = x :=
  ⟨(fibreEquiv X).linearEquiv ℝ, fun _ => rfl⟩

/-- **The rank.** The fibres are real vector spaces of dimension `n`. -/
theorem finrank_fibre (n k : ℕ) (X : grassmannian n k) :
    letI := ((canonicalBundle n k).2 X).1
    letI := ((canonicalBundle n k).2 X).2
    Module.finrank ℝ {p // (canonicalBundle n k).1 p = X} = n := by
  let _ := ((canonicalBundle n k).2 X).1
  let _ := ((canonicalBundle n k).2 X).2
  obtain ⟨e, -⟩ := exists_linearEquiv_fibre n k X
  exact e.finrank_eq.trans X.2

/-- The vector of a linear combination of two points of a fibre is the linear combination of
their vectors. -/
theorem incl_mk_add_smul (n k : ℕ) (X : grassmannian n k) (t₁ t₂ : ℝ) (x₁ x₂ : X.1) :
    incl (mk X (t₁ • x₁ + t₂ • x₂)) = (X, t₁ • vec (mk X x₁) + t₂ • vec (mk X x₂)) :=
  rfl

/-- The multiplication of the vectors of the fibres by scalars, `(t, (X, x)) ↦ (X, t x)`, is
continuous. -/
theorem continuous_smul (n k : ℕ) :
    Continuous fun q : ℝ × Space n k =>
      mk (TotalSpace.proj q.2) (q.1 • TotalSpace.snd q.2) :=
  (isClosedEmbedding_incl n k).isInducing.continuous_iff.2
    (show Continuous fun q : ℝ × Space n k => ((canonicalBundle n k).1 q.2, q.1 • vec q.2) from
      ((canonicalBundle n k).1.continuous.comp _root_.continuous_snd).prodMk
        (continuous_fst.smul ((continuous_vec n k).comp _root_.continuous_snd)))

/-- **The fibre.** The plane `X` is embedded in the total space as a closed subspace, by
`x ↦ (X, x)`. -/
theorem isClosedEmbedding_mk (n k : ℕ) (X : grassmannian n k) :
    Topology.IsClosedEmbedding (mk X) := by
  have := t2Space_grassmannian n k
  have h1 : Topology.IsClosedEmbedding fun x : EuclideanSpace ℝ (Fin (n + k)) => (X, x) :=
    ⟨isEmbedding_prodMkRight X, by
      have h2 : range (fun x : EuclideanSpace ℝ (Fin (n + k)) => (X, x)) = {X} ×ˢ univ := by
        ext ⟨Y, y⟩
        simp [eq_comm]
      rw [h2]
      exact isClosed_singleton.prod isClosed_univ⟩
  have h3 : Topology.IsClosedEmbedding (incl ∘ mk X) :=
    h1.comp X.1.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal
  exact (Topology.IsClosedEmbedding.of_comp_iff (isClosedEmbedding_incl n k)).1 h3

/-- The image of the plane `X` is the fibre of the projection over `X`. -/
theorem range_mk (n k : ℕ) (X : grassmannian n k) :
    range (mk X) = {p | (canonicalBundle n k).1 p = X} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · rintro rfl
    exact ⟨TotalSpace.snd p, rfl⟩

/-- The fibre of the projection over a plane is homeomorphic to `ℝⁿ`. -/
theorem nonempty_homeomorph_fibre (n k : ℕ) (X : grassmannian n k) :
    Nonempty ({p : Space n k // (canonicalBundle n k).1 p = X} ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  have e1 : X.1 ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [X.2, finrank_euclideanSpace_fin])
  have e2 : X.1 ≃ₜ range (mk X) := (isClosedEmbedding_mk n k X).isEmbedding.toHomeomorph
  have e3 : range (mk X) ≃ₜ {p : Space n k // (canonicalBundle n k).1 p = X} :=
    Homeomorph.setCongr (range_mk n k X)
  exact ⟨(e3.symm.trans e2.symm).trans e1.toHomeomorph⟩

/-! ### Values -/

/-- For `n = 0` the total space is a point: the fibre over the one point of `Gr(0, k)` is
zero. -/
theorem subsingleton_zero (k : ℕ) : Subsingleton (Space 0 k) := by
  refine ⟨fun p p' => injective_incl 0 k ?_⟩
  obtain ⟨X₀, hX₀, h⟩ := exists_eq_bot_and_forall_eq k
  have h1 : ∀ p : Space 0 k, vec p = 0 := fun p => by
    have h2 : ((canonicalBundle 0 k).1 p).1 = ⊥ := by rw [h ((canonicalBundle 0 k).1 p), hX₀]
    have h3 := vec_mem p
    rw [h2] at h3
    exact (Submodule.mem_bot ℝ).1 h3
  rw [incl_apply, incl_apply, h1 p, h1 p', h ((canonicalBundle 0 k).1 p),
    h ((canonicalBundle 0 k).1 p')]

/-- For `k = 0` the total space is `ℝⁿ`, the one fibre of a bundle over a point, by the
homeomorphism that sends a point to its vector. -/
theorem exists_homeomorph_euclideanSpace (n : ℕ) :
    ∃ e : Space n 0 ≃ₜ EuclideanSpace ℝ (Fin (n + 0)), ∀ p : Space n 0, e p = vec p := by
  obtain ⟨X₀, hX₀, h⟩ := exists_eq_top_and_forall_eq n
  refine ⟨{ toFun := vec
            invFun := fun x => mk X₀ ⟨x, show x ∈ X₀.1 from hX₀ ▸ Submodule.mem_top⟩
            left_inv := fun p => injective_incl n 0
              (Prod.ext (h ((canonicalBundle n 0).1 p)).symm rfl)
            right_inv := fun x => rfl
            continuous_toFun := continuous_vec n 0
            continuous_invFun := (isClosedEmbedding_incl n 0).isInducing.continuous_iff.2
              (show Continuous fun x : EuclideanSpace ℝ (Fin (n + 0)) => (X₀, x) from
                continuous_const.prodMk continuous_id) }, fun p => rfl⟩

/-! ### The canonical line bundle -/

/-- **The canonical line bundle** over the projective space `Gr(1, 1 + k)`: the vectors of the
fibre over the line through a vector `v` are multiples of `v`. -/
theorem exists_smul_eq_of_eq_span (k : ℕ) (v : EuclideanSpace ℝ (Fin (1 + k)))
    (p : Space 1 k) (hp : ((canonicalBundle 1 k).1 p).1 = Submodule.span ℝ {v}) :
    ∃ c : ℝ, c • v = vec p := by
  have h1 := vec_mem p
  rw [hp] at h1
  exact Submodule.mem_span_singleton.1 h1

/-- Every multiple of a vector `v ≠ 0` is a vector of the fibre over the line through `v`. -/
theorem exists_eq_span (k : ℕ) (v : EuclideanSpace ℝ (Fin (1 + k))) (hv : v ≠ 0) (c : ℝ) :
    ∃ p : Space 1 k, ((canonicalBundle 1 k).1 p).1 = Submodule.span ℝ {v} ∧ vec p = c • v :=
  ⟨mk ⟨Submodule.span ℝ {v}, finrank_span_singleton hv⟩
    ⟨c • v, Submodule.mem_span_singleton.2 ⟨c, rfl⟩⟩, rfl, rfl⟩

/-- **A pair that is not a point of the bundle.** The second basis vector of the plane is not
a vector of the fibre over the first coordinate axis. -/
theorem not_exists_eq_span_single :
    ¬∃ p : Space 1 1,
      ((canonicalBundle 1 1).1 p).1 =
        Submodule.span ℝ {EuclideanSpace.single (0 : Fin (1 + 1)) (1 : ℝ)} ∧
      vec p = EuclideanSpace.single 1 1 := by
  rintro ⟨p, hp, hp'⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_eq_span 1 _ p hp
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + 1)) => x 1) (hc.trans hp')
  simp at h1

/-- **The Möbius bundle.** Every continuous section of the canonical line bundle over the
circle `Gr(1, 2)` vanishes at some line. -/
theorem exists_vec_eq_zero_of_section (s : grassmannian 1 1 → Space 1 1)
    (hs : Continuous s) (hs' : ∀ X, (canonicalBundle 1 1).1 (s X) = X) : ∃ X, vec (s X) = 0 := by
  let u : ℝ → EuclideanSpace ℝ (Fin (1 + 1)) := fun θ => !₂[Real.cos θ, Real.sin θ]
  have hu : Continuous u :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin)
  have hu1 : ∀ θ, inner ℝ (u θ) (u θ) = 1 := fun θ => by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [u]
  have hu0 : ∀ θ, u θ ≠ 0 := fun θ h => by
    have h1 := hu1 θ
    rw [h, inner_zero_left] at h1
    exact zero_ne_one h1
  let L : ℝ → grassmannian 1 1 := fun θ =>
    q 1 1 ⟨fun _ => u θ, linearIndependent_unique_iff.2 (hu0 θ)⟩
  have hL : Continuous L :=
    (isQuotientMap_q 1 1).continuous.comp ((continuous_pi fun _ => hu).subtype_mk _)
  have hL1 : ∀ θ, (L θ).1 = Submodule.span ℝ {u θ} := fun θ => by
    show Submodule.span ℝ (range fun _ : Fin 1 => u θ) = _
    rw [range_const]
  have huπ : u Real.pi = -u 0 := by
    ext i
    fin_cases i <;> simp [u]
  have hLπ : L Real.pi = L 0 := Subtype.ext (by
    rw [hL1, hL1, huπ, ← Set.neg_singleton, Submodule.span_neg])
  let f : ℝ → ℝ := fun θ => inner ℝ (vec (s (L θ))) (u θ)
  have hf : Continuous f := ((continuous_vec 1 1).comp (hs.comp hL)).inner hu
  have hfπ : f Real.pi = -f 0 := by
    simp only [f]
    rw [hLπ, huπ, inner_neg_right]
  obtain ⟨θ, hθ⟩ : ∃ θ, f θ = 0 := by
    rcases le_total (f 0) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨0, h⟩ ⟨Real.pi, by rw [hfπ]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨Real.pi, by rw [hfπ]; linarith⟩ ⟨0, h⟩
  refine ⟨L θ, ?_⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_eq_span 1 (u θ) (s (L θ)) (by rw [hs', hL1])
  have h1 : c = 0 := by
    have h2 : f θ = c := by
      simp only [f]
      rw [← hc, inner_smul_left, hu1]
      simp
    rw [← h2, hθ]
  rw [← hc, h1, zero_smul]

/-! ### Local triviality -/

/-- The comparison of the orthogonal projection onto a plane `X` with that onto a plane `X₀`:
the operator `P₀ Q + (1 - P₀) (1 - Q)` of `ℝ^{n+k}`, for the orthogonal projections `P₀` onto
`X₀` and `Q` onto `X`.  On `X` it is `P₀`. -/
noncomputable def comparison {n k : ℕ} (X₀ X : grassmannian n k) :
    EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) :=
  X₀.1.starProjection * X.1.starProjection + (1 - X₀.1.starProjection) * (1 - X.1.starProjection)

/-- The comparison with the projection onto `X₀` depends continuously on the plane. -/
theorem continuous_comparison {n k : ℕ} (X₀ : grassmannian n k) :
    Continuous (comparison X₀) := by
  have h1 : Continuous fun X : grassmannian n k => X.1.starProjection :=
    continuous_subtype_val.comp (continuous_ofPlane n k)
  exact (continuous_const.mul h1).add (continuous_const.mul (continuous_const.sub h1))

/-- On the vectors of the plane `X` the comparison is the orthogonal projection onto `X₀`. -/
theorem comparison_apply_of_mem {n k : ℕ} (X₀ X : grassmannian n k)
    {x : EuclideanSpace ℝ (Fin (n + k))} (hx : x ∈ X.1) :
    comparison X₀ X x = X₀.1.starProjection x := by
  have h1 : X.1.starProjection x = x := Submodule.starProjection_eq_self_iff.2 hx
  simp [comparison, h1]

/-- When the comparison is invertible, its inverse carries the plane `X₀` into the plane `X`. -/
theorem inverse_comparison_apply_mem {n k : ℕ} (X₀ X : grassmannian n k)
    (h : IsUnit (comparison X₀ X)) {y : EuclideanSpace ℝ (Fin (n + k))} (hy : y ∈ X₀.1) :
    Ring.inverse (comparison X₀ X) y ∈ X.1 := by
  have h1 := Submodule.isIdempotentElem_starProjection (K := X₀.1)
  have h2 := Submodule.isIdempotentElem_starProjection (K := X.1)
  have h3 := congrArg (fun f : EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] _ => f y)
    (h1.mul_inverse_comparison h2 h)
  simp only [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.2 hy] at h3
  exact Submodule.starProjection_eq_self_iff.1 h3

/-- **Local triviality.** Every plane `X₀` has an open neighbourhood `U` in the Grassmannian
over which the canonical bundle is a product: the part of the total space over `U` is
homeomorphic to `U × X₀`, by the map that keeps the plane and projects the vector orthogonally
to `X₀`, a linear map on each fibre. -/
theorem exists_homeomorph_prod (n k : ℕ) (X₀ : grassmannian n k) :
    ∃ U : Set (grassmannian n k), IsOpen U ∧ X₀ ∈ U ∧
      ∃ e : {p : Space n k // (canonicalBundle n k).1 p ∈ U} ≃ₜ U × X₀.1,
        ∀ p, ((e p).1 : grassmannian n k) = (canonicalBundle n k).1 p.1 ∧
          ((e p).2 : EuclideanSpace ℝ (Fin (n + k))) = X₀.1.starProjection (vec p.1) := by
  refine ⟨{X | IsUnit (comparison X₀ X)}, Units.isOpen.preimage (continuous_comparison X₀), ?_,
    ?_⟩
  · show IsUnit (comparison X₀ X₀)
    have h1 : comparison X₀ X₀ = 1 :=
      (Submodule.isIdempotentElem_starProjection (K := X₀.1)).mul_self_add_one_sub_mul_self
    rw [h1]
    exact isUnit_one
  have hinv : Continuous fun z : {X : grassmannian n k | IsUnit (comparison X₀ X)} × X₀.1 =>
      Ring.inverse (comparison X₀ z.1.1) (z.2 : EuclideanSpace ℝ (Fin (n + k))) := by
    refine Continuous.clm_apply (continuous_iff_continuousAt.2 fun z => ?_)
      (continuous_subtype_val.comp _root_.continuous_snd)
    obtain ⟨u, hu⟩ := z.1.2
    have h1 : ContinuousAt Ring.inverse (comparison X₀ z.1.1) :=
      hu ▸ NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp
      (f := fun z : {X : grassmannian n k | IsUnit (comparison X₀ X)} × X₀.1 =>
        comparison X₀ z.1.1) h1 ((continuous_comparison X₀).comp
      (continuous_subtype_val.comp continuous_fst)).continuousAt
  refine ⟨{ toFun := fun p => (⟨(canonicalBundle n k).1 p.1, p.2⟩,
              ⟨X₀.1.starProjection (vec p.1), Submodule.starProjection_apply_mem _ _⟩)
            invFun := fun z => ⟨mk z.1.1 ⟨Ring.inverse (comparison X₀ z.1.1) z.2,
              inverse_comparison_apply_mem X₀ z.1.1 z.1.2 z.2.2⟩, z.1.2⟩
            left_inv := fun p => Subtype.ext (injective_incl n k (Prod.ext rfl ?_))
            right_inv := fun z => Prod.ext rfl (Subtype.ext ?_)
            continuous_toFun := (((canonicalBundle n k).1.continuous.comp
              continuous_subtype_val).subtype_mk _).prodMk
                ((X₀.1.starProjection.continuous.comp ((continuous_vec n k).comp
                  continuous_subtype_val)).subtype_mk _)
            continuous_invFun := ((isClosedEmbedding_incl n k).isInducing.continuous_iff.2
              (show Continuous fun z : {X : grassmannian n k | IsUnit (comparison X₀ X)} × X₀.1 =>
                  (z.1.1, Ring.inverse (comparison X₀ z.1.1)
                    (z.2 : EuclideanSpace ℝ (Fin (n + k)))) from
                (continuous_subtype_val.comp continuous_fst).prodMk hinv)).subtype_mk _ },
    fun p => ⟨rfl, rfl⟩⟩
  · show Ring.inverse (comparison X₀ ((canonicalBundle n k).1 p.1))
      (X₀.1.starProjection (vec p.1)) = vec p.1
    rw [← comparison_apply_of_mem X₀ _ (vec_mem p.1), ← mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ p.2]
    rfl
  · show X₀.1.starProjection (Ring.inverse (comparison X₀ z.1.1)
      (z.2 : EuclideanSpace ℝ (Fin (n + k)))) = z.2
    rw [← comparison_apply_of_mem X₀ _ (inverse_comparison_apply_mem X₀ z.1.1 z.1.2 z.2.2),
      ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ z.1.2]
    rfl

/-! ### The link with the subspaces of rank `n` -/

/-- Two points of the total space of `Grassmannian.Tautological` with the same plane and the
same vector are equal. -/
theorem tautological_ext {n k : ℕ}
    (a b : TotalSpace (EuclideanSpace ℝ (Fin n))
      (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin (n + k))) n))
    (h1 : a.proj = b.proj)
    (h2 : (a.snd : EuclideanSpace ℝ (Fin (n + k))) = b.snd) : a = b := by
  obtain ⟨X, x⟩ := a
  obtain ⟨Y, y⟩ := b
  obtain rfl : X = Y := h1
  have h3 : x = y := Subtype.ext h2
  rw [h3]

/-- **The link with `Grassmannian.Tautological`.** The total space of the canonical bundle is
the total space of the family `Grassmannian.Tautological` of the subspaces of rank `n` of
`ℝ^{n+k}`, by a homeomorphism that keeps the plane and the vector of each point. -/
theorem exists_homeomorph_tautological (n k : ℕ) :
    ∃ e : Space n k ≃ₜ TotalSpace (EuclideanSpace ℝ (Fin n))
        (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin (n + k))) n),
      ∀ p : Space n k, (e p).proj.1 = ((canonicalBundle n k).1 p).1 ∧
        ((e p).snd : EuclideanSpace ℝ (Fin (n + k))) = vec p := by
  obtain ⟨h, hh⟩ := exists_homeomorph_grassmannian n k
  have hh' : ∀ Y : Grassmannian ℝ (EuclideanSpace ℝ (Fin (n + k))) n, (h.symm Y).1 = Y.1 :=
    fun Y => by rw [← hh (h.symm Y), h.apply_symm_apply]
  have hc : Continuous fun y : TotalSpace (EuclideanSpace ℝ (Fin n))
      (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin (n + k))) n) =>
      (y.proj, (y.snd : EuclideanSpace ℝ (Fin (n + k)))) := continuous_induced_dom
  refine ⟨{ toFun := fun p => ⟨h ((canonicalBundle n k).1 p), ⟨vec p, by
              rw [hh]
              exact vec_mem p⟩⟩
            invFun := fun y => mk (h.symm y.proj) ⟨y.snd, by
              show (y.snd : EuclideanSpace ℝ (Fin (n + k))) ∈ (h.symm y.proj).1
              rw [hh']
              exact y.snd.2⟩
            left_inv := fun p => injective_incl n k
              (Prod.ext (h.symm_apply_apply ((canonicalBundle n k).1 p)) rfl)
            right_inv := fun y => tautological_ext _ _ (h.apply_symm_apply y.proj) rfl
            continuous_toFun := continuous_induced_rng.2
              (show Continuous fun p : Space n k => (h ((canonicalBundle n k).1 p), vec p) from
                (h.continuous.comp (canonicalBundle n k).1.continuous).prodMk (continuous_vec n k))
            continuous_invFun := (isClosedEmbedding_incl n k).isInducing.continuous_iff.2
              (show Continuous fun y : TotalSpace (EuclideanSpace ℝ (Fin n))
                  (Grassmannian.Tautological ℝ (EuclideanSpace ℝ (Fin (n + k))) n) =>
                  (h.symm y.proj, (y.snd : EuclideanSpace ℝ (Fin (n + k)))) from
                (h.symm.continuous.comp (continuous_fst.comp hc)).prodMk
                  (_root_.continuous_snd.comp hc)) },
    fun p => ⟨hh ((canonicalBundle n k).1 p), rfl⟩⟩

end TopCat.canonicalBundle.Sanity
