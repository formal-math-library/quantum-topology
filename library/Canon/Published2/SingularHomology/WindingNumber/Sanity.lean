import Canon.Export.LinkHom.WindingColour.Sanity
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Links2.SingularHomology.LocalDegreePush
import Canon.Lemmas.Links2.SingularHomology.WindingNumber
import Canon.Published2.SingularHomology.LocalDegree.Sanity
import Canon.Published2.SingularHomology.WindingNumber
import Canon.Published2.WindingCochain.Sanity

/-!
# Tests for winding numbers of cycles and degrees of maps on cycles

* The boundary of an affine simplex winds once around its interior points, with the sign of the
  determinant of the edge vectors.
* The winding number is additive and locally constant, and it vanishes exactly on the cycles that
  bound in the complement of the point.
* In the plane it is the number of turns of the angle, `Published2.WindingCochain.windingCochain`,
  and for closed paths it is their winding number, `Published2.Winding.windingNumber`.
* The winding number about `a` is the degree of the map `x ↦ x - a`.
* The degree of a map on a cycle does not change under homotopies without zeros on the cycle.
-/

noncomputable section

namespace Published2.SingularHomology.WindingNumberSanity

open CategoryTheory Simplicial Opposite AlgebraicTopology Module
open scoped Topology Real

variable {n : ℕ} {a : EuclideanSpace ℝ (Fin (n + 1))}

/-- The winding number of a cycle is the local degree of every chain with this boundary. -/
theorem windingNumber_eq_localDegree {z : singularChain (EuclideanSpace ℝ (Fin (n + 1))) n}
    (c : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1))
    (hc : singularChainBoundary _ (n + 1) c.1 = z) : windingNumber a z = localDegree a c :=
  windingNumber_eq c hc

/-- A cycle of positive dimension which misses the point is the boundary of a chain, so that it has
a winding number. -/
theorem exists_relativeCycle {a : EuclideanSpace ℝ (Fin (n + 2))}
    {z : singularChain (EuclideanSpace ℝ (Fin (n + 2))) (n + 1)}
    (hz : z ∈ subspaceChains ℤ {a}ᶜ (n + 1)) (h0 : singularChainBoundary _ (n + 1) z = 0) :
    ∃ c : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2),
      singularChainBoundary _ (n + 2) c.1 = z ∧ windingNumber a z = localDegree a c := by
  have : ContractibleSpace (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 2)))) :=
    (Homeomorph.Set.univ _).contractibleSpace
  obtain ⟨c, -, hc⟩ := exists_boundary_eq_of_contractibleSpace
    (S := (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 2)))))
    ((mem_singularChainsIn_iff z).2 fun _ _ _ => trivial) h0
  exact ⟨⟨c, mem_relativeCycles_int.2 (hc ▸ hz)⟩, hc, windingNumber_eq _ hc⟩

/-- The boundary of `k` times a positively oriented simplex winds `k` times around the interior
points. -/
theorem windingNumber_single {τ : C(stdSimplex ℝ (Fin (n + 2)), EuclideanSpace ℝ (Fin (n + 1)))}
    (h : IsPositiveSimplex (OpenPartialHomeomorph.refl _) a τ) (k : ℤ) :
    windingNumber a (singularChainBoundary _ (n + 1)
      (Finsupp.single (SingularSimplex.ofMap τ) k)) = k := by
  obtain ⟨hk, h1⟩ := h.localDegree_single k
  exact (windingNumber_eq ⟨_, hk⟩ rfl).trans h1

/-- The boundary of an affine simplex winds once around its interior points, with the sign of the
determinant of the edge vectors. -/
theorem windingNumber_affineSimplex (v : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1)))
    (t : stdSimplex ℝ (Fin (n + 2))) (ht : ∀ k, 0 < t k)
    (hv : (LocalDegreeSanity.edgeMatrix v).det ≠ 0) :
    windingNumber (∑ k, t k • v k) (singularChainBoundary _ (n + 1)
      (Finsupp.single (LocalDegreeSanity.affineSimplex v) (1 : ℤ))) =
        SignType.sign (LocalDegreeSanity.edgeMatrix v).det := by
  obtain ⟨h, hdeg⟩ := LocalDegreeSanity.localDegree_affineSimplex v t ht hv
  rw [← hdeg]
  exact windingNumber_eq _ rfl

/-- The boundary of a chain which misses the point does not wind around it. -/
theorem windingNumber_boundary_of_mem {c : singularChain (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)}
    (hc : c ∈ subspaceChains ℤ {a}ᶜ (n + 1)) :
    windingNumber a (singularChainBoundary _ (n + 1) c) = 0 := by
  have h : c ∈ relativeCycles ℤ {a}ᶜ (n + 1) :=
    mem_relativeCycles_int.2 (singularChainBoundary_mem_singularChainsIn hc)
  rw [windingNumber_eq ⟨c, h⟩ rfl]
  exact LocalDegreeSanity.localDegree_eq_zero_of_mem _ hc

/-- The boundary of a relative boundary is that of a chain of the subspace. -/
theorem exists_boundary_eq_of_homologousRel_zero {X : Type} [TopologicalSpace X] {S : Set X}
    {c : singularChain X (n + 1)} (h : HomologousRel S c 0) :
    ∃ u ∈ singularChainsIn X S (n + 1),
      singularChainBoundary X (n + 1) u = singularChainBoundary X (n + 1) c := by
  obtain ⟨w, u, hu, hw⟩ := h
  refine ⟨-u, neg_mem hu, ?_⟩
  have h1 := singularChainBoundary_singularChainBoundary n w
  rw [hw, map_sub, map_sub, map_zero, zero_sub, sub_eq_zero] at h1
  rw [map_neg, ← h1, neg_neg]

/-- The boundaries that do not wind around the point are those that bound in its complement. -/
theorem windingNumber_eq_zero_iff {z : singularChain (EuclideanSpace ℝ (Fin (n + 1))) n}
    (hz : ∃ c : relativeCycles ℤ {a}ᶜ (n + 1), singularChainBoundary _ (n + 1) c.1 = z) :
    windingNumber a z = 0 ↔
      ∃ u ∈ subspaceChains ℤ {a}ᶜ (n + 1), singularChainBoundary _ (n + 1) u = z := by
  refine ⟨fun h => ?_, fun ⟨u, hu, h⟩ => h ▸ windingNumber_boundary_of_mem hu⟩
  obtain ⟨c, hc⟩ := hz
  rw [windingNumber_eq c hc, LocalDegreeSanity.localDegree_eq_zero_iff] at h
  obtain ⟨u, hu, h1⟩ := exists_boundary_eq_of_homologousRel_zero (mem_relativeBoundaries_int.1 h)
  exact ⟨u, hu, h1.trans hc⟩

/-- The winding number is additive. -/
theorem windingNumber_add {z z' : singularChain (EuclideanSpace ℝ (Fin (n + 1))) n}
    (hz : ∃ c : relativeCycles ℤ {a}ᶜ (n + 1), singularChainBoundary _ (n + 1) c.1 = z)
    (hz' : ∃ c : relativeCycles ℤ {a}ᶜ (n + 1), singularChainBoundary _ (n + 1) c.1 = z') :
    windingNumber a (z + z') = windingNumber a z + windingNumber a z' := by
  obtain ⟨c, hc⟩ := hz
  obtain ⟨c', hc'⟩ := hz'
  rw [windingNumber_eq c hc, windingNumber_eq c' hc', ← map_add]
  refine windingNumber_eq (c + c') ?_
  rw [← hc, ← hc']
  exact map_add (singularChainBoundary _ (n + 1)) _ _

/-- The winding number is locally constant in the point. -/
theorem eventually_windingNumber_eq {z : singularChain (EuclideanSpace ℝ (Fin (n + 1))) n}
    (hz : ∃ c : relativeCycles ℤ {a}ᶜ (n + 1), singularChainBoundary _ (n + 1) c.1 = z) :
    ∀ᶠ b in 𝓝 a, windingNumber b z = windingNumber a z := by
  obtain ⟨c, hc⟩ := hz
  filter_upwards [LocalDegreeSanity.eventually_localDegree_eq c] with b ⟨hb, h⟩
  rw [windingNumber_eq c hc, ← h]
  exact windingNumber_eq ⟨c.1, hb⟩ hc

/-- The value is zero for a chain which meets the point. -/
theorem windingNumber_of_notMem {z : singularChain (EuclideanSpace ℝ (Fin (n + 1))) n}
    (h : z ∉ subspaceChains ℤ {a}ᶜ n) : windingNumber a z = 0 :=
  windingNumber_eq_zero fun h' => h h'.2

/-- The value is zero for a chain which is not a boundary. -/
theorem windingNumber_of_forall_ne {z : singularChain (EuclideanSpace ℝ (Fin (n + 1))) n}
    (h : ∀ c : singularChain (EuclideanSpace ℝ (Fin (n + 1))) (n + 1),
      singularChainBoundary _ (n + 1) c ≠ z) : windingNumber a z = 0 :=
  windingNumber_eq_zero fun ⟨⟨c, hc⟩, _⟩ => h c hc

variable {X : Type} [TopologicalSpace X] {v : C(X, EuclideanSpace ℝ (Fin (n + 1)))}

/-- A map without zeros on a chain has degree zero on the boundary. -/
theorem mapDegree_boundary_eq_zero {A : Set X} (hv : ∀ x ∈ A, v x ≠ 0)
    {c : singularChain X (n + 1)} (hc : c ∈ subspaceChains ℤ A (n + 1)) :
    mapDegree v (singularChainBoundary X (n + 1) c) = 0 := by
  have h := windingNumber_boundary_of_mem (a := 0)
    (singularChainPush_mem_singularChainsIn (n + 1) v (T := {0}ᶜ) hv hc)
  rwa [singularChainBoundary_singularChainPush] at h

/-- The degree on a cycle does not change under a homotopy without zeros on the cycle. -/
theorem mapDegree_eq_of_homotopy {w : C(X, EuclideanSpace ℝ (Fin (n + 1)))} (H : v.Homotopy w)
    {A : Set X} (hH : ∀ t, ∀ x ∈ A, H (t, x) ≠ 0) {z : singularChain X n}
    (hz : z ∈ subspaceChains ℤ A n) (h0 : singularChainBoundary X n z = 0) :
    mapDegree v z = mapDegree w z := by
  obtain ⟨r, hr, hr0, -⟩ := exists_singularChainBoundary_prismOperator H.toContinuousMap n z
  have hv : homotopySlice H.toContinuousMap 0 = v := ContinuousMap.ext fun x => H.map_zero_left x
  have hw : homotopySlice H.toContinuousMap 1 = w := ContinuousMap.ext fun x => H.map_one_left x
  rw [hr0 h0, sub_zero, hv, hw] at hr
  have hP := prismOperator_mem_singularChainsIn H.toContinuousMap n (T := {0}ᶜ)
    (fun x hx t => hH t x hx) hz
  have hvz : singularChainPush n v z ∈ singularChainsIn _ {0}ᶜ n :=
    singularChainPush_mem_singularChainsIn n v (T := {0}ᶜ)
      (fun x hx => H.map_zero_left x ▸ hH 0 x hx) hz
  obtain ⟨b, hb⟩ : ∃ b : singularChain (EuclideanSpace ℝ (Fin (n + 1))) n,
    singularChainBoundary _ (n + 1) (prismOperator H.toContinuousMap n z) = b := ⟨_, rfl⟩
  have e : singularChainPush n w z = singularChainPush n v z + b := by
    rw [← hb, hr, add_sub_cancel]
  have hb0 := windingNumber_boundary_of_mem hP
  have hbm := singularChainBoundary_mem_singularChainsIn hP
  rw [hb] at hb0 hbm
  rw [mapDegree_eq_windingNumber, mapDegree_eq_windingNumber, e]
  by_cases h : ∃ c, singularChainBoundary _ (n + 1) c = singularChainPush n v z
  · rw [windingNumber_add (exists_relativeCycles_iff.2 ⟨h, hvz⟩)
      (exists_relativeCycles_iff.2 ⟨⟨_, hb⟩, hbm⟩), hb0, add_zero]
  · rw [windingNumber_eq_zero fun h' => h h'.1, windingNumber_eq_zero fun ⟨⟨c, hc⟩, _⟩ => h
      ⟨c - prismOperator H.toContinuousMap n z, by rw [map_sub, hc, hb, add_sub_cancel_right]⟩]

/-- An affine map whose only zero is the point `a` has on a cycle the degree given by the winding
number about `a` and the sign of the determinant. -/
theorem mapDegree_affineMap
    {A : EuclideanSpace ℝ (Fin (n + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1))} (ha : A a = 0)
    (hdet : LinearMap.det A.linear ≠ 0) {z : singularChain (EuclideanSpace ℝ (Fin (n + 1))) n}
    (hz : ∃ c : relativeCycles ℤ {a}ᶜ (n + 1), singularChainBoundary _ (n + 1) c.1 = z) :
    mapDegree ⟨A, A.continuous_of_finiteDimensional⟩ z =
      SignType.sign (LinearMap.det A.linear) * windingNumber a z := by
  obtain ⟨c, hc, hcz⟩ : ∃ c : singularChain (EuclideanSpace ℝ (Fin (n + 1))) (n + 1),
      c ∈ relativeCycles ℤ {a}ᶜ (n + 1) ∧ singularChainBoundary _ (n + 1) c = z :=
    hz.elim fun c hc => ⟨c.1, c.2, hc⟩
  have hA : Function.Injective A := by
    rw [← AffineMap.linear_injective_iff]
    exact (LinearMap.equivOfDetNeZero A.linear hdet).injective
  let f : C(EuclideanSpace ℝ (Fin (n + 1)), EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨A, A.continuous_of_finiteDimensional⟩
  have hcm := mem_relativeCycles_int.1 hc
  have h1 := singularChainPush_mem_singularChainsIn (n + 1 - 1) f (S := {a}ᶜ) (T := {0}ᶜ)
    (fun x hx h0 => hx (hA (h0.trans ha.symm))) hcm
  rw [← singularChainBoundary_singularChainPush] at h1
  have h : singularChainPush (n + 1) f c ∈ relativeCycles ℤ {0}ᶜ (n + 1) :=
    mem_relativeCycles_int.2 h1
  rw [windingNumber_eq ⟨c, hc⟩ hcz, ← hcz]
  exact (mapDegree_boundary f h).trans
    (localDegree_push hA (Filter.Eventually.of_forall fun _ => rfl) hdet ha hc h)

/-- The winding number about `a` is the degree of the map `x ↦ x - a`. -/
theorem mapDegree_sub {z : singularChain (EuclideanSpace ℝ (Fin (n + 1))) n}
    (hz : ∃ c : relativeCycles ℤ {a}ᶜ (n + 1), singularChainBoundary _ (n + 1) c.1 = z) :
    mapDegree ⟨fun x => x - a, by fun_prop⟩ z = windingNumber a z := by
  have h := mapDegree_affineMap (A := AffineMap.id ℝ _ - AffineMap.const ℝ _ a)
    (sub_self a) (by simp) hz
  rw [AffineMap.sub_linear, AffineMap.const_linear, AffineMap.id_linear, sub_zero, LinearMap.det_id,
    sign_one, SignType.coe_one, one_mul] at h
  exact h

/-- An equilateral triangle around the origin, run through counterclockwise. -/
theorem edgeMatrix_triangle {ω ω' : ℂ} {s : ℝ} (hs : 0 < s) (hω : ω.re = -1 / 2)
    (hω' : ω'.re = -1 / 2) (h : ω.im = s) (h' : ω'.im = -s) :
    0 < (LocalDegreeSanity.edgeMatrix fun k : Fin 3 =>
      Complex.orthonormalBasisOneI.repr (![1, ω, ω'] k)).det ∧
    ∑ k : Fin 3, (1 / 3 : ℝ) • Complex.orthonormalBasisOneI.repr (![1, ω, ω'] k) = 0 := by
  constructor
  · rw [Matrix.det_fin_two]
    simp [LocalDegreeSanity.edgeMatrix, hω, hω', h, h']
    nlinarith
  · ext i
    fin_cases i
    · simp [Fin.sum_univ_three, hω, hω']
      norm_num
    · simp [Fin.sum_univ_three, h, h']

/-- The real coordinates of the plane, as a complex function. -/
def planeCoordinate : C(EuclideanSpace ℝ (Fin 2), ℂ) :=
  ⟨_, Complex.orthonormalBasisOneI.repr.symm.continuous⟩

/-- In the plane the local degree at the origin of a relative cycle is the value on it of the
cocycle of the zeros of the complex coordinate. -/
theorem linearCombination_zeroCocycle (c : singularChain (EuclideanSpace ℝ (Fin 2)) 2)
    (h : c ∈ relativeCycles ℤ {0}ᶜ 2) :
    Finsupp.linearCombination ℤ (WindingCochain.zeroCocycle planeCoordinate) c =
      localDegree (0 : EuclideanSpace ℝ (Fin 2)) ⟨c, h⟩ := by
  let ω : ℂ := Complex.exp ((2 * π / 3 : ℝ) * Complex.I)
  let ω' : ℂ := Complex.exp ((-(2 * π / 3) : ℝ) * Complex.I)
  have hcos : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  obtain ⟨hdet, hsum⟩ := edgeMatrix_triangle (ω := ω) (ω' := ω') (s := Real.sin (2 * π / 3))
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    ((Complex.exp_ofReal_mul_I_re _).trans hcos)
    ((Complex.exp_ofReal_mul_I_re _).trans ((Real.cos_neg _).trans hcos))
    (Complex.exp_ofReal_mul_I_im _) ((Complex.exp_ofReal_mul_I_im _).trans (Real.sin_neg _))
  have hσ := LocalDegreeSanity.isOrientationCycleAt_affineSimplex
    (t := ⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num⟩)
    (fun _ => show (0 : ℝ) < 1 / 3 by norm_num) hdet
  change IsOrientationCycleAt id _ (∑ k : Fin 3, (1 / 3 : ℝ) •
    Complex.orthonormalBasisOneI.repr (![1, ω, ω'] k)) at hσ
  rw [hsum] at hσ
  obtain ⟨w, u, hu, hwu⟩ := (localDegree_eq_iff_homologousRel hσ (z := ⟨c, h⟩)).1 rfl
  generalize localDegree (0 : EuclideanSpace ℝ (Fin 2)) ⟨c, h⟩ = d at hwu ⊢
  change singularChainBoundary _ 3 w = d • _ - c - u at hwu
  -- the cocycle of the zeros counts the triangle once
  have h1 : WindingCochain.zeroCocycle planeCoordinate (LocalDegreeSanity.affineSimplex
      fun k : Fin 3 => Complex.orthonormalBasisOneI.repr (![1, ω, ω'] k)) = 1 := by
    rw [← WindingCochain.Sanity.zeroCocycle_id, ← ContinuousMap.id_comp planeCoordinate,
      WindingCochain.Sanity.zeroCocycle_comp, singularCochainMap_apply]
    congr 1
    refine (TopCat.toSSetObjEquiv (TopCat.of ℂ) (op ⦋2⦌)).injective (ContinuousMap.ext fun t => ?_)
    change Complex.orthonormalBasisOneI.repr.symm (∑ k, t k • Complex.orthonormalBasisOneI.repr _) =
      ∑ k, t k • ![1, ω, ω'] k
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, LinearIsometryEquiv.symm_apply_apply]
  have h2 : Finsupp.linearCombination ℤ (WindingCochain.zeroCocycle planeCoordinate) u = 0 := by
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    change u τ • WindingCochain.zeroCocycle planeCoordinate τ = 0
    rw [WindingCochain.Sanity.zeroCocycle_eq_zero fun s hs => ?_, smul_zero]
    refine (mem_singularChainsIn_iff u).1 hu τ hτ s ?_
    exact (map_eq_zero_iff _ Complex.orthonormalBasisOneI.repr.symm.injective).1 hs
  have h3 := linearCombination_singularCoboundary_eq (R := ℝ) 2
    (WindingCochain.zeroCocycle planeCoordinate) w
  rw [hwu, map_sub, map_sub, h2, sub_zero, map_zsmul, Finsupp.linearCombination_single, h1,
    one_smul, WindingCochain.Sanity.zeroCocycle_mem_cocycles planeCoordinate, zsmul_one] at h3
  have h4 : Finsupp.linearCombination ℤ (0 : singularCochain (EuclideanSpace ℝ (Fin 2)) ℝ 3) w =
      0 := LinearMap.congr_fun (Finsupp.linearCombination_zero _ _ ℤ) w
  exact (sub_eq_zero.1 (h3.symm.trans h4)).symm

/-- In the plane the degree of a map on a cycle is the number of turns of its angle along the
cycle. -/
theorem mapDegree_eq_windingCochain (f : C(X, ℂ)) {z : singularChain X 1}
    (hz : z ∈ subspaceChains ℤ {x | f x ≠ 0} 1) (h0 : singularChainBoundary X 1 z = 0) :
    (mapDegree (ContinuousMap.comp ⟨_, Complex.orthonormalBasisOneI.repr.continuous⟩ f) z : ℝ) =
      Finsupp.linearCombination ℤ (WindingCochain.windingCochain f) z := by
  let e : C(ℂ, EuclideanSpace ℝ (Fin 2)) := ⟨_, Complex.orthonormalBasisOneI.repr.continuous⟩
  have he : planeCoordinate.comp (e.comp f) = f :=
    ContinuousMap.ext fun x => Complex.orthonormalBasisOneI.repr.symm_apply_apply (f x)
  have hgz : singularChainPush 1 (e.comp f) z ∈ singularChainsIn _ {0}ᶜ 1 :=
    singularChainPush_mem_singularChainsIn 1 _ (S := {x | f x ≠ 0}) (T := {0}ᶜ)
      (fun x hx h => hx ((map_eq_zero_iff _ Complex.orthonormalBasisOneI.repr.injective).1 h)) hz
  obtain ⟨c, hc, hw⟩ := exists_relativeCycle hgz (by
    rw [singularChainBoundary_singularChainPush, h0, map_zero])
  have h1 := linearCombination_singularCoboundary_eq (R := ℝ) 1
    (WindingCochain.windingCochain planeCoordinate) c.1
  rw [hc] at h1
  refine (congrArg _ hw).trans ((linearCombination_zeroCocycle c.1 c.2).symm.trans (h1.trans ?_))
  have h2 : WindingCochain.windingCochain planeCoordinate ∘ singularSimplexMap 1 (e.comp f) =
      WindingCochain.windingCochain f := by
    conv_rhs => rw [← he]
    rfl
  rw [← h2]
  exact Finsupp.linearCombination_mapDomain ℤ _ z

/-- A closed path in the plane, seen as a singular cycle, has the winding number of the path. -/
theorem windingNumber_ofPath {x q : EuclideanSpace ℝ (Fin 2)} (γ : Path x x) (h : ∀ t, γ t ≠ q) :
    (windingNumber q (Finsupp.single (SingularSimplex.ofPath γ) 1) : ℝ) =
      Winding.windingNumber (Complex.orthonormalBasisOneI.repr.symm q)
        ⟨fun t => ⟨Complex.orthonormalBasisOneI.repr.symm (γ t),
          Complex.orthonormalBasisOneI.repr.symm.injective.ne (h t)⟩, by fun_prop⟩ := by
  let f : C(EuclideanSpace ℝ (Fin 2), ℂ) :=
    ⟨fun y => Complex.orthonormalBasisOneI.repr.symm (y - q), by fun_prop⟩
  have hf (y) : f y = 0 ↔ y = q :=
    (map_eq_zero_iff _ Complex.orthonormalBasisOneI.repr.symm.injective).trans sub_eq_zero
  have h0 : singularChainBoundary _ 1 (Finsupp.single (SingularSimplex.ofPath γ) 1) = 0 := by
    rw [singularChainBoundary_single_succ, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
      SingularSimplex.δ_one_ofPath]
    simp
  have h1 {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : ∀ t, γ t ∈ S) :
      Finsupp.single (SingularSimplex.ofPath γ) 1 ∈ subspaceChains ℤ S 1 :=
    single_mem_singularChainsIn_of_forall_mem _
      (fun s => SingularSimplex.toMap_ofPath γ s ▸ hS _) 1
  have h2 := mapDegree_eq_windingCochain f (h1 fun t => mt (hf _).1 (h t)) h0
  obtain ⟨c, hc, -⟩ := exists_relativeCycle (h1 (S := {q}ᶜ) h) h0
  have h3 := mapDegree_sub ⟨c, hc⟩
  have e : ContinuousMap.comp ⟨_, Complex.orthonormalBasisOneI.repr.continuous⟩ f =
      ⟨fun x => x - q, by fun_prop⟩ :=
    ContinuousMap.ext fun y => Complex.orthonormalBasisOneI.repr.apply_symm_apply (y - q)
  have he (t) : SingularSimplex.edgePath (SingularSimplex.ofPath γ) t = γ t :=
    (SingularSimplex.toMap_ofPath γ _).trans
      (congrArg γ (stdSimplexHomeomorphUnitInterval.apply_symm_apply t))
  rw [e, h3, Finsupp.linearCombination_single, one_smul, WindingCochain.windingCochain,
    dif_pos fun t => mt (hf _).1 (he t ▸ h t)] at h2
  refine h2.trans (congrArg (fun g => (Winding.logChange g).im / (2 * π))
    (ContinuousMap.ext fun t => Subtype.ext ?_))
  change f _ - 0 = _
  rw [he, sub_zero]
  exact map_sub Complex.orthonormalBasisOneI.repr.symm _ _

/-- The winding numbers of the curves of a plane diagram are the winding numbers of these curves as
singular cycles. -/
theorem isWindingNumber_iff {n : ℕ} (D : Diagram.PlaneDiagram n) (i : Fin n)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : ∀ t, D i t ≠ q) (γ : Path (D i 0) (D i 0))
    (hγ : ∀ t, γ t = D i (2 * π * t)) (k : ℤ) : Export.IsWindingNumber D i q k ↔
      windingNumber q (Finsupp.single (SingularSimplex.ofPath γ) 1) = k := by
  suffices h : ∀ m, Export.IsWindingNumber D i q m →
      windingNumber q (Finsupp.single (SingularSimplex.ofPath γ) 1) = m by
    obtain ⟨m, hm⟩ := Export.WindingColourSanity.exists_isWindingNumber hq
    exact ⟨h k, fun hk => (h m hm).symm.trans hk ▸ hm⟩
  rintro m ⟨-, θ, hθ, hD, hm⟩
  have h1 := windingNumber_ofPath γ fun t => hγ t ▸ hq _
  rw [Winding.windingNumber_eq_of_polar (θ := fun t => θ (2 * π * t)) (by fun_prop)
    fun t => ?_] at h1
  · rw [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, hm, add_sub_cancel_left,
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] at h1
    exact_mod_cast h1
  · have h2 := congrArg Complex.orthonormalBasisOneI.repr.symm (hD (2 * π * t))
    rw [map_smul, map_sub, ← LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr.symm,
      map_sub, ← hγ] at h2
    refine h2.trans ?_
    rw [Complex.real_smul, Complex.exp_mul_I]
    congr 1
    simp

/-- In the plane the degree of the `m`-th power of a map is `m` times the degree of the map. -/
theorem mapDegree_pow (f : C(X, ℂ)) (m : ℕ) {z : singularChain X 1}
    (hz : z ∈ subspaceChains ℤ {x | f x ≠ 0} 1) (h0 : singularChainBoundary X 1 z = 0) :
    mapDegree (ContinuousMap.comp ⟨_, Complex.orthonormalBasisOneI.repr.continuous⟩ (f ^ m)) z =
      m * mapDegree (ContinuousMap.comp ⟨_, Complex.orthonormalBasisOneI.repr.continuous⟩ f) z := by
  have hz' : z ∈ subspaceChains ℤ {x | (f ^ m) x ≠ 0} 1 :=
    singularChainsIn_mono (fun x hx => pow_ne_zero m hx) 1 hz
  have h : (mapDegree (ContinuousMap.comp ⟨_, Complex.orthonormalBasisOneI.repr.continuous⟩
      (f ^ m)) z : ℝ) =
      m * mapDegree (ContinuousMap.comp ⟨_, Complex.orthonormalBasisOneI.repr.continuous⟩ f) z := by
    rw [mapDegree_eq_windingCochain _ hz' h0, mapDegree_eq_windingCochain _ hz h0,
      Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    obtain ⟨L, hL⟩ := WindingCochain.Sanity.exists_log ((mem_singularChainsIn_iff z).1 hz σ hσ)
    rw [WindingCochain.Sanity.windingCochain_eq_of_exp L hL,
      WindingCochain.Sanity.windingCochain_eq_of_exp ((m : ℂ) • L) fun s => ?_]
    · simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, ← Complex.ofReal_natCast,
        Complex.im_ofReal_mul, mul_div_assoc, mul_smul_comm]
    · rw [ContinuousMap.smul_apply, smul_eq_mul, Complex.exp_nat_mul, hL]
      rfl
  exact_mod_cast h

end Published2.SingularHomology.WindingNumberSanity

end
