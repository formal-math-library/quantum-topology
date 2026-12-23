/-
Tests and examples for the Witten–Reshetikhin–Turaev space at the parameter `k`.
-/
import Canon.WRT.LevelSpace
import Canon.Published3.QuantumRep.InvariantForm.Sanity
import Canon.WRT.HeegaardSplitting.Sanity
import Canon.Lemmas.Export.TQFT.TorusLevels
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.WRT.CliffordVectors
import Canon.Lemmas.WRT.Representation
import Canon.Lemmas.WRT.WittenRootValues

/-!
# Tests for the Witten–Reshetikhin–Turaev space `V_k(Σ)`

The tests are about the space `WRT.LevelSpace k s` of a Heegaard splitting `s` of the 3-sphere
at the parameter `k`, that is, at `ζ_k = -exp(iπ/(2k))`.

* The root: `ζ_k` is a primitive `4k`-th root of unity, the number `-exp(iπ/(2k))`.
* Every surface: the vector of the empty link is not zero; the space carries exactly one
  Witten–Reshetikhin–Turaev representation of the skein algebra at `ζ_k`; for `k = 2`, the
  level zero, the space is a line and the vectors of the non-empty links vanish.
* The sphere, split into two hemispheres: the space is not zero, and a line for `k = 2`.
* The torus, split along the Clifford torus: the meridian of the first solid torus multiplies
  the vector of the empty link by `-2 cos(π/k)`, which is `0`, `-1`, `-√2` for `k = 2, 3, 4`;
  the curve of slope `(1, 1)` sends it to `exp(-3πi/(2k))` times the vector of the core of the
  solid torus, which is not zero for `k ≥ 3`; the space has dimension `k - 1` for `k ≥ 2`.
* The Hermitian inner product, a form for which mirror images of links are adjoint: every surface
  has one for `k = 2`; for `k ≥ 2` the coloured cores of the solid torus are an orthonormal basis of
  the space of the torus.
-/

namespace WRT

namespace LevelSpaceSanity

open scoped Manifold ContDiff
open Skein Set HeegaardSplittingSanity

/-! ### The root of unity -/

/-- The root `ζ_k` is a primitive `4k`-th root of unity: the theory of parameter `k` is the
theory of Blanchet, Habegger, Masbaum and Vogel with `p = 2k`, taken at a primitive `2p`-th
root. -/
theorem isPrimitiveRoot_levelRoot {k : ℕ} (hk : 1 ≤ k) :
    IsPrimitiveRoot ((levelRoot k : ℂˣ) : ℂ) (4 * k) :=
  isPrimitiveRoot_neg_exp hk

/-- The root `ζ_k` is the number `-exp(iπ/(2k))`. -/
theorem coe_levelRoot (k : ℕ) :
    ((levelRoot k : ℂˣ) : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k)) :=
  rfl

/-- For `k = 2` the root is a primitive eighth root of unity: `ζ_2 ^ 4 = -1`. -/
theorem levelRoot_two_pow_four : ((levelRoot 2 : ℂˣ) : ℂ) ^ 4 = -1 := by
  have h := (isPrimitiveRoot_levelRoot (k := 2) (by norm_num)).pow (n := 8) (a := 4) (b := 2)
    (by norm_num) (by norm_num)
  exact h.eq_neg_one_of_two_right

/-! ### Every surface -/

section Splitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F] [T2Space F]
  {oF : Manifold.Orientation J F} {g : ℕ}

omit [T2Space F] in
/-- **The space is not zero**: for every surface and every parameter `k` the vector of the
empty link is not zero. -/
theorem ofLink_empty_ne_zero (k : ℕ) (s : HeegaardSplitting oF g) :
    ∀ v : LevelSpace k s, v = BHMVSpace.ofLink s ℂ (levelRoot k) ∅ → v ≠ 0 := by
  intro v hv
  subst hv
  exact s.mk_mk_empty_ne_zero ℂ (levelRoot k)

/-- **The natural morphism of algebras**: the space `V_k(Σ)` carries exactly one
Witten–Reshetikhin–Turaev representation of the skein algebra of the surface at `ζ_k`, the
homomorphism of algebras sending a skein to its operator. -/
theorem existsUnique_isRepresentation (k : ℕ) (s : HeegaardSplitting oF g) :
    ∃! ρ : SkeinAlgebra oF ℂ (levelRoot k) →ₐ[ℂ] Module.End ℂ (LevelSpace k s),
      IsRepresentation s ℂ (levelRoot k) ρ :=
  s.existsUnique_isRepresentation ℂ (levelRoot k)

omit [T2Space F] in
/-- **Level zero**: for `k = 2` the vector of every non-empty framed link of the first
handlebody is zero. -/
theorem ofLink_eq_zero_two (s : HeegaardSplitting oF g) {K : FramedLink (𝓡 3) s.lower}
    (hK : (K : Set s.lower).Nonempty) :
    ∀ v : LevelSpace 2 s, v = BHMVSpace.ofLink s ℂ (levelRoot 2) K → v = 0 := by
  rintro v rfl
  refine (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_ker.2 ?_)
  refine SkeinModule.hom_ext s.upperOrientation ℂ _ fun L₂ => ?_
  obtain ⟨L, hL⟩ := s.exists_framedLink_union K L₂
  rw [s.isUnionPairing_hopfPairing ℂ _ K L₂ L hL, LinearMap.zero_apply]
  obtain ⟨e, -, -, he, -⟩ :=
    SkeinModule.exists_linearEquiv_sphere (R := ℂ) s.orientation (levelRoot 2)
  have h1 : SkeinModule.mk s.orientation ℂ (levelRoot 2) L =
      e (SkeinModule.mk s.orientation ℂ (levelRoot 2) L) • SkeinModule.mk s.orientation ℂ _ ∅ :=
    e.injective (by rw [map_smul, he, smul_eq_mul, mul_one])
  have h2 := congrArg (SkeinModule.emptyIndicator s.orientation ℂ _ levelRoot_two_pow_four) h1
  have hne : (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Nonempty := by
    rw [hL]
    exact (hK.image _).inl
  rw [SkeinModule.emptyIndicator_mk_of_nonempty s.orientation ℂ _ levelRoot_two_pow_four hne,
    map_smul, SkeinModule.emptyIndicator_mk_empty, smul_eq_mul, mul_one] at h2
  rw [h1, ← h2, zero_smul]

omit [T2Space F] in
/-- **Level zero**: for `k = 2` every vector is a multiple of the vector of the empty link. -/
theorem eq_smul_two (s : HeegaardSplitting oF g) (v : LevelSpace 2 s) :
    ∃ a : ℂ, v = a • (BHMVSpace.ofLink s ℂ (levelRoot 2) ∅ : LevelSpace 2 s) := by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ (levelRoot 2)) v
  refine SkeinModule.induction_on
    (p := fun u => ∃ a : ℂ, BHMVSpace.mk s ℂ _ u = a • BHMVSpace.ofLink s ℂ (levelRoot 2) ∅)
    s.lowerOrientation ℂ _ u (fun K => ?_) ?_ ?_
  · rcases (K : Set s.lower).eq_empty_or_nonempty with hK | hK
    · exact ⟨1, by rw [one_smul, FramedLink.ext (hK.trans FramedLink.coe_empty.symm)]; rfl⟩
    · exact ⟨0, by rw [zero_smul]; exact ofLink_eq_zero_two s hK _ rfl⟩
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, add_smul]⟩
  · rintro r x ⟨a, ha⟩
    exact ⟨r * a, by rw [map_smul, ha, smul_smul]⟩

omit [T2Space F] in
/-- **Level zero**: for `k = 2` the space of every surface is a line. -/
theorem finrank_levelSpace_two (s : HeegaardSplitting oF g) :
    Module.finrank ℂ (LevelSpace 2 s) = 1 :=
  finrank_eq_one _ (ofLink_empty_ne_zero 2 s _ rfl) fun v => (eq_smul_two s v).imp fun _ h => h.symm

/-- **The Hermitian inner product at level zero**: for `k = 2` the space of every surface has a
positive definite Hermitian form in which mirror images of links are adjoint. -/
theorem exists_isInvariantForm_two (s : HeegaardSplitting oF g) :
    ∃ B : LevelSpace 2 s →ₗ[ℂ] LevelSpace 2 s →ₛₗ[starRingEnd ℂ] ℂ,
      (∀ v, v ≠ 0 → 0 < (B v v).re) ∧ Published3.QuantumRep.IsInvariantForm s (levelRoot 2) B := by
  have := s.compactSpace
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ (levelRoot 2)
  classical
  obtain ⟨B, h1, h2, -, h4⟩ := s.exists_form_of_line (eq_smul_two s)
    (fun L => if (L : Set (F × ℝ)).Nonempty then 0 else 1)
    (fun L => by
      split_ifs with hL
      · rw [zero_smul]
        refine LinearMap.ext fun v => ?_
        obtain ⟨a, rfl⟩ := eq_smul_two s v
        obtain ⟨K, hK⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower
          s.coe_collar L (L' := ∅) (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
        have hne : (K : Set s.lower).Nonempty := by
          rw [hK]
          exact (hL.image _).inl
        have h := ofLink_eq_zero_two s hne _ rfl
        rw [map_smul, BHMVSpace.ofLink, s.skeinOperator_mk ℂ (levelRoot 2),
          s.isCollarAction_collarAction ℂ (levelRoot 2) L ∅ K
            (by rw [FramedLink.coe_empty]; exact disjoint_empty _) hK]
        exact (congrArg (fun w : LevelSpace 2 s => a • w) h).trans
          (smul_zero (A := LevelSpace 2 s) a)
      · have h0 : L = ∅ := SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.1 hL)
        rw [h0, one_smul, ← hρ]
        exact map_one ρ)
    (fun L L' hL => by
      rw [hL, Set.image_nonempty]
      split_ifs <;> simp) 1
  have h5 : ∀ v, B v v = 0 → v = 0 := fun v hv => by
    by_contra hne
    simpa [hv] using h4 one_pos v hne
  exact ⟨B, h4 one_pos, h1, ⟨fun v hv => h5 v (hv v), fun v hv => h5 v (hv v)⟩, h2⟩

end Splitting

/-! ### The sphere -/

/-- **The space of the 2-sphere**: for every pole `v` the 3-sphere has a Heegaard splitting of
genus zero into the two hemispheres around `-v` and `v`; for every parameter `k` its space is
not zero, and for `k = 2` it is a line. -/
theorem exists_levelSpace_sphere (k : ℕ) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ s : HeegaardSplitting (Manifold.sphereOrientation 2) 0,
      s.lower = lowerHemisphere v ∧ s.upper = upperHemisphere v ∧
        (∃ w : LevelSpace k s, w ≠ 0) ∧ Module.finrank ℂ (LevelSpace 2 s) = 1 := by
  obtain ⟨s, hl, hu, -⟩ := exists_heegaardSplitting_hemispheres v
  exact ⟨s, hl, hu, ⟨_, ofLink_empty_ne_zero k s _ rfl⟩, finrank_levelSpace_two s⟩

/-! ### The torus -/

section Torus

/-- **The meridian on the vector of the empty link**: in the space of the torus, split along
the Clifford torus, the operator of the meridian of the first solid torus multiplies the vector
of the empty link by `-2 cos(π/k)`, the value of the trivial knot at `ζ_k`. -/
theorem skeinOperator_meridian (k : ℕ) (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar) :
    ∀ v : LevelSpace k s, v = BHMVSpace.ofLink s ℂ (levelRoot k) ∅ →
      skeinOperator s ℂ (levelRoot k)
          (curveClass Surface.torusOrientation ℂ (levelRoot k) (torusCurve 0 1)) v =
        ((-(2 * Real.cos (Real.pi / k)) : ℝ) : ℂ) • v := by
  intro v hv
  subst hv
  exact Clifford.skeinOperator_meridian_wittenRoot s hl hb k

/-- **Values of the meridian**: on the vector of the empty link of the torus the meridian acts
as `0` for `k = 2`, as `-1` for `k = 3` and as `-√2` for `k = 4`. -/
theorem skeinOperator_meridian_values (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar) :
    (∀ v : LevelSpace 2 s, v = BHMVSpace.ofLink s ℂ (levelRoot 2) ∅ →
      skeinOperator s ℂ (levelRoot 2)
          (curveClass Surface.torusOrientation ℂ (levelRoot 2) (torusCurve 0 1)) v = 0) ∧
    (∀ v : LevelSpace 3 s, v = BHMVSpace.ofLink s ℂ (levelRoot 3) ∅ →
      skeinOperator s ℂ (levelRoot 3)
          (curveClass Surface.torusOrientation ℂ (levelRoot 3) (torusCurve 0 1)) v = -v) ∧
    ∀ v : LevelSpace 4 s, v = BHMVSpace.ofLink s ℂ (levelRoot 4) ∅ →
      skeinOperator s ℂ (levelRoot 4)
          (curveClass Surface.torusOrientation ℂ (levelRoot 4) (torusCurve 0 1)) v =
        ((-√2 : ℝ) : ℂ) • v := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have h := skeinOperator_meridian 2 s hl hb v hv
    have hc : ((-(2 * Real.cos (Real.pi / (2 : ℕ))) : ℝ) : ℂ) = 0 := by
      rw [Nat.cast_ofNat, Real.cos_pi_div_two]
      norm_num
    rw [hc, zero_smul] at h
    exact h
  · have h := skeinOperator_meridian 3 s hl hb v hv
    have hc : ((-(2 * Real.cos (Real.pi / (3 : ℕ))) : ℝ) : ℂ) = -1 := by
      rw [Nat.cast_ofNat, Real.cos_pi_div_three]
      norm_num
    rw [hc, neg_one_smul] at h
    exact h
  · have h := skeinOperator_meridian 4 s hl hb v hv
    have hc : -(2 * Real.cos (Real.pi / (4 : ℕ))) = -√2 := by
      rw [Nat.cast_ofNat, Real.cos_pi_div_four]
      ring
    rw [hc] at h
    exact h

/-- **The twist**: for `k ≥ 3` the vector of the core of the first solid torus, the image of
the vector of the empty link under the operator of the longitude `(1, 0)`, is not zero, and the
operator of the curve of slope `(1, 1)` sends the vector of the empty link to
`exp(-3πi/(2k))` times it: one twist of the framing multiplies a vector by `(-ζ_k³)^{∓1}`. -/
theorem skeinOperator_torusCurve_one_one {k : ℕ} (hk : 3 ≤ k)
    (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar) :
    ∀ v : LevelSpace k s, v = BHMVSpace.ofLink s ℂ (levelRoot k) ∅ →
      skeinOperator s ℂ (levelRoot k)
          (curveClass Surface.torusOrientation ℂ (levelRoot k) (torusCurve 1 0)) v ≠ 0 ∧
      skeinOperator s ℂ (levelRoot k)
          (curveClass Surface.torusOrientation ℂ (levelRoot k) (torusCurve 1 1)) v =
        Complex.exp (-(3 * Real.pi * Complex.I / (2 * k))) •
          skeinOperator s ℂ (levelRoot k)
            (curveClass Surface.torusOrientation ℂ (levelRoot k) (torusCurve 1 0)) v := by
  intro v hv
  subst hv
  exact ⟨Clifford.skeinOperator_longitude_wittenRoot_ne_zero s hb hk,
    Clifford.skeinOperator_torusCurve_one_one_wittenRoot s hl hb k⟩

/-- Let the vectors `c n`, where `c (-1) = c d = 0` and `c 0, …, c (d - 1)` form a basis, be
eigenvectors of `M` with real eigenvalues, and let `C` send `c n` to `c (n + 1) + c (n - 1)`. For
the inner product with this orthonormal basis both operators are self-adjoint. -/
private theorem exists_orthonormal {V : Type*} [AddCommGroup V] [Module ℂ V] {d : ℕ} {c : ℤ → V}
    (h0 : c (-1) = 0) (hd : c d = 0) (hli : LinearIndependent ℂ fun i : Fin d => c (i : ℕ))
    (hspan : ⊤ ≤ Submodule.span ℂ (range fun i : Fin d => c (i : ℕ))) {M C : Module.End ℂ V}
    {l : ℤ → ℂ} (hM : ∀ n, M (c n) = l n • c n) (hl : ∀ n, starRingEnd ℂ (l n) = l n)
    (hC : ∀ n, C (c n) = c (n + 1) + c (n - 1)) :
    ∃ (b : Module.Basis (Fin d) ℂ V) (B : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ),
      (∀ i, b i = c (i : ℕ)) ∧ (∀ v w, B w v = starRingEnd ℂ (B v w)) ∧
      (∀ v, B v v = 0 → v = 0) ∧ (∀ v w, B (M v) w = B v (M w)) ∧
      (∀ v w, B (C v) w = B v (C w)) ∧ ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  let b : Module.Basis (Fin d) ℂ V := Module.Basis.mk hli hspan
  have hbi : ∀ i, b i = c (i : ℕ) := fun i => by simp only [b, Module.Basis.mk_apply]
  let B : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
      (fun v w => ∑ i, b.repr v i * starRingEnd ℂ (b.repr w i))
      (fun v v' w => by simp [add_mul, Finset.sum_add_distrib])
      (fun c v w => by simp [Finset.mul_sum, mul_assoc])
      (fun v w w' => by simp [mul_add, Finset.sum_add_distrib])
      (fun c v w => by simp [Finset.mul_sum, mul_left_comm])
  have hBb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := fun i j => by
    simp [B, Finsupp.single_apply]
  have hherm : ∀ v w, B w v = starRingEnd ℂ (B v w) := fun v w => by simp [B, mul_comm]
  have hcol : ∀ (m : ℤ) (j : Fin d), -1 ≤ m → m ≤ d →
      B (c m) (b j) = if m = (j : ℕ) then 1 else 0 := by
    intro m j h1 h2
    have hj := j.2
    rcases h1.eq_or_lt with rfl | h1
    · rw [h0, map_zero, LinearMap.zero_apply, if_neg (by omega)]
    rcases h2.eq_or_lt with rfl | h2
    · rw [hd, map_zero, LinearMap.zero_apply, if_neg (by omega)]
    · lift m to ℕ using (by omega)
      rw [← hbi ⟨m, by omega⟩, hBb]
      exact if_congr (by simp [Fin.ext_iff]) rfl rfl
  have hself : ∀ T : Module.End ℂ V, (∀ i j, B (T (b i)) (b j) = B (b i) (T (b j))) →
      ∀ v w, B (T v) w = B v (T w) := fun T hT v w =>
    LinearMap.congr_fun₂ (LinearMap.ext_basis b b (B := B.comp T) (B' := B.compl₂ T) hT) v w
  refine ⟨b, B, hbi, hherm, fun v hv => ?_, hself M fun i j => ?_, hself C fun i j => ?_, hBb⟩
  · have h : ∑ i, Complex.normSq (b.repr v i) = 0 := by
      have h1 : B v v = ((∑ i, Complex.normSq (b.repr v i) : ℝ) : ℂ) := by
        simp [B, Complex.mul_conj]
      exact_mod_cast h1.symm.trans hv
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _] at h
    exact b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => Complex.normSq_eq_zero.1 (h i (by simp)))
  · rw [hbi i, hbi j, hM, hM, ← hbi, ← hbi, map_smul, LinearMap.smul_apply, map_smulₛₗ, hBb, hl]
    split_ifs with h
    · rw [h]
    · simp
  · have hi := i.2
    have hj := j.2
    rw [hherm (C (b j)), hbi i, hbi j, hC, hC, ← hbi i, ← hbi j, map_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply, hcol _ j (by omega) (by omega),
      hcol _ j (by omega) (by omega), hcol _ i (by omega) (by omega),
      hcol _ i (by omega) (by omega), map_add, apply_ite (starRingEnd ℂ),
      apply_ite (starRingEnd ℂ), map_one, map_zero, add_comm]
    exact congrArg₂ (· + ·) (if_congr (by omega) rfl rfl) (if_congr (by omega) rfl rfl)

/-- If the operators of the meridian and of the longitude of the torus are self-adjoint for a form,
then mirror images of links are adjoint. -/
private theorem adjoint_of_torus {A : ℂˣ} (hA : (A : ℂ) ^ 4 ≠ 1)
    (hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ))
    (s : HeegaardSplitting Surface.torusOrientation 1)
    {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : ∀ x ∈ ({curveClass Surface.torusOrientation ℂ A (torusCurve 0 1),
      curveClass Surface.torusOrientation ℂ A (torusCurve 1 0)} :
        Set (SkeinAlgebra Surface.torusOrientation ℂ A)),
      ∀ v w, B (skeinOperator s ℂ A x v) w = B v (skeinOperator s ℂ A x w))
    (x : SkeinAlgebra Surface.torusOrientation ℂ A) (v w : BHMVSpace s ℂ A) :
    B (skeinOperator s ℂ A x v) w =
      B v (skeinOperator s ℂ A (QuantumRep.mirrorConj Surface.torusOrientation hc x) w) := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  simp only [← hρ] at hB ⊢
  have hx := Algebra.mem_top (R := ℂ) (x := x)
  rw [← Export.CliffordTorus.adjoin_meridian_longitude_eq_top hA] at hx
  revert v w
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    have h : QuantumRep.mirrorConj Surface.torusOrientation hc x = x := by
      rcases hx with rfl | rfl <;> exact mirrorConj_curveClass hc _
    rw [h]
    exact hB x hx
  | algebraMap r =>
    intro v w
    rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ (QuantumRep.mirrorConj _ hc),
      QuantumRep.mirrorConj_one _ hc]
    simp
  | add x y _ _ hx hy => intro v w; simp [map_add, hx v w, hy v w]
  | mul x y _ _ hx hy =>
    intro v w
    rw [QuantumRep.mirrorConj_mul _ hc, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, hx, hy]

/-- **The Hermitian space of the torus**: for `k ≥ 2` the space of the torus, split along the
Clifford torus, has dimension `k - 1`; the vectors of the core of the first solid torus coloured by
`S_0, …, S_(k-2)` are an orthonormal basis for a Hermitian form in which mirror images of links are
adjoint. -/
theorem exists_isInvariantForm_torus {k : ℕ} (hk : 2 ≤ k)
    (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar) :
    ∃ (b : Module.Basis (Fin (k - 1)) ℂ (LevelSpace k s))
      (B : LevelSpace k s →ₗ[ℂ] LevelSpace k s →ₛₗ[starRingEnd ℂ] ℂ),
      (∀ i, b i = skeinOperator s ℂ (levelRoot k)
          (Polynomial.aeval (R := ℂ) (A := SkeinAlgebra Surface.torusOrientation ℂ (levelRoot k))
            (curveClass Surface.torusOrientation ℂ (levelRoot k) (torusCurve 1 0))
            (Polynomial.Chebyshev.S ℂ (i : ℕ))) (BHMVSpace.ofLink s ℂ (levelRoot k) ∅)) ∧
        Published3.QuantumRep.IsInvariantForm s (levelRoot k) B ∧
          ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  have hA := isPrimitiveRoot_levelRoot (k := k) (by omega)
  have hc : starRingEnd ℂ (levelRoot k : ℂ) = (((levelRoot k)⁻¹ : ℂˣ) : ℂ) :=
    conj_eq_inv_of_isPrimitiveRoot (IsPrimitiveRoot.coe_units_iff.1 hA) (by omega)
  have hconj : ∀ n : ℤ, starRingEnd ℂ ((levelRoot k ^ n : ℂˣ) : ℂ) =
      ((levelRoot k ^ (-n) : ℂˣ) : ℂ) := fun n => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hc, zpow_neg, ← inv_zpow, Units.val_zpow_eq_zpow_val]
  obtain ⟨b, B, hbi, hherm, hpos, hM, hC, hBb⟩ := exists_orthonormal (d := k - 1)
    (Export.CliffordTorus.colour_neg_one s (A := levelRoot k))
    (by rw [Nat.cast_sub (by omega)]; exact Export.CliffordTorus.colour_eq_zero s hl hb hk hA)
    (Export.TorusLevels.linearIndependent_colour s hl hb fun m h0 hm => by
      rw [← pow_mul]
      exact hA.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    (Export.CliffordTorus.span_colour_eq_top s hl hb hk hA).ge
    (Export.CliffordTorus.meridian_colour s hl hb)
    (fun n => by rw [map_neg, map_add, hconj, hconj, neg_neg, add_comm])
    (Export.CliffordTorus.longitude_colour s)
  refine ⟨b, B, hbi, ⟨hherm, ⟨fun v hv => hpos v (hv v), fun v hv => hpos v (hv v)⟩,
    fun L L' hL v w => ?_⟩, hBb⟩
  rw [adjoint_of_torus (hA.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)) hc s ?_,
    QuantumRep.mirrorConj_mk _ hc hL]
  rintro x (rfl | rfl)
  exacts [hM, hC]

/-- **The space of the torus**: the two solid tori bounded by the Clifford torus form a Heegaard
splitting of genus one of the 3-sphere, and for every `k ≥ 2` its space has dimension `k - 1`. -/
theorem exists_levelSpace_torus :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      s.lower = Clifford.lower ∧ s.bicollar = Clifford.bicollar ∧
        ∀ k : ℕ, 2 ≤ k → Module.finrank ℂ (LevelSpace k s) = k - 1 := by
  obtain ⟨s, hl, -, hb⟩ := Clifford.exists_heegaardSplitting
  refine ⟨s, hl, hb, fun k hk => ?_⟩
  obtain ⟨b, -⟩ := exists_isInvariantForm_torus hk s hl hb
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

end Torus

end LevelSpaceSanity

end WRT
