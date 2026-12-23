import Canon.Topology.VectorBundle.Clutching

open Bundle Topology Matrix OnePoint

local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)

namespace Bundle

section Sphere

variable (𝕜 : Type*) [RCLike 𝕜] {k n : ℕ}

/-- Over a point `x` of the overlap retracting to `y` on the equator, the `D₋ → D₊` transition of
`E_f` is multiplication by the matrix `f(y)`: `(x, v)` in `D₋`-coordinates is `(x, f(y) v)` in
`D₊`-coordinates.
Catalogue: ht-con-clutching-construction-2. -/
theorem clutchingCore_coordChange_of_retraction (f : C(𝕊 k, GL (Fin n) 𝕜)) (y : 𝕊 k)
    (x : 𝕊 (k + 1)) (hx : equatorRetraction x = y) (w : Fin n → 𝕜) :
    (clutchingCore 𝕜 f).coordChange false true x (WithLp.toLp 2 w) =
      WithLp.toLp 2 ((f y : Matrix (Fin n) (Fin n) 𝕜) *ᵥ w) := by
  show clutchingTransition 𝕜 f false true x _ = _
  simp [clutchingTransition, hx]

/-- The constant clutching function `f ≡ 1` glues by the identity: every coordinate change of
`E_1` is the identity, so `E_1` is the trivial bundle `S^{k+1} × 𝕜ⁿ`.
Catalogue: ht-con-clutching-construction-2. -/
theorem clutchingCore_one_coordChange (i j : Bool) (x : 𝕊 (k + 1)) :
    (clutchingCore 𝕜 (k := k) (n := n) 1).coordChange i j x = ContinuousLinearMap.id 𝕜 _ := by
  cases i <;> cases j <;> simp [clutchingCore, clutchingTransition] <;> rfl

/-- A clutching map, if it exists, is unique: the law `Φ[f] = [E_f]` determines it.
Catalogue: ht-con-clutching-map. -/
theorem clutchingMap_subsingleton : Subsingleton (ClutchingMap 𝕜 k n) := by
  constructor
  rintro ⟨Φ, hΦ⟩ ⟨Ψ, hΨ⟩
  have : Φ = Ψ := funext fun c => Quotient.inductionOn c fun f => (hΦ f).trans (hΨ f).symm
  subst this; rfl

/-- A clutching map exists iff homotopic clutching functions give isomorphic bundles.
Catalogue: ht-con-clutching-map. -/
theorem nonempty_clutchingMap_iff : Nonempty (ClutchingMap 𝕜 k n) ↔
    ∀ f g : C(𝕊 k, GL (Fin n) 𝕜), f.Homotopic g → (clutchingSetoid 𝕜 k n).r f g := by
  constructor
  · rintro ⟨Φ⟩ f g h
    exact Quotient.exact ((Φ.toFun_mk f).symm.trans ((congrArg Φ.toFun
      (Quotient.sound (s := ContinuousMap.homotopicSetoid _ _) h)).trans (Φ.toFun_mk g)))
  · intro H
    exact ⟨⟨Quotient.lift (fun f => Quotient.mk _ f) fun f g h => Quotient.sound (H f g h),
      fun _ => rfl⟩⟩

/-- In rank zero the clutching map exists: `GL₀(𝕜)` is a point, so homotopic clutching functions
are equal and their bundles trivially isomorphic.
Catalogue: ht-con-clutching-map. -/
theorem nonempty_clutchingMap_rank_zero (k : ℕ) : Nonempty (ClutchingMap 𝕜 k 0) := by
  have hGL : Subsingleton (GL (Fin 0) 𝕜) :=
    ⟨fun a b => Units.ext (Matrix.ext fun i => Fin.elim0 i)⟩
  refine (nonempty_clutchingMap_iff 𝕜).2 fun f g _ => ?_
  rw [show f = g from ContinuousMap.ext fun _ => Subsingleton.elim _ _]

end Sphere

section Generalized

variable {R : Type*} [Semiring R] {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)] [TopologicalSpace (TotalSpace F E)]

/-- A point `z ∈ S¹` as a point of the closed unit disk. -/
def circleToDisk (z : Circle) : Metric.closedBall (0 : ℂ) 1 := ⟨z, by simp [Circle.norm_coe]⟩

/-- The two disks `D₀` and `D∞` of `S²` are glued along `S¹` by the identity.
Catalogue: ht-con-clutching-construction-3. -/
theorem clutchingDisk_circle (z : Circle) :
    clutchingDisk false (circleToDisk z) = clutchingDisk true (circleToDisk z) := by
  have h : (starRingEnd ℂ (z : ℂ))⁻¹ = z := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_inv, inv_inv]
  show ((z : ℂ) : OnePoint ℂ) =
    if (z : ℂ) = 0 then ∞ else (((starRingEnd ℂ (z : ℂ))⁻¹ : ℂ) : OnePoint ℂ)
  rw [if_neg (Circle.coe_ne_zero z), h]

/-- The two disks cover `S² = ℂ ∪ {∞}`: every point is `z ∈ D₀` or `1/z̄` for `z ∈ D∞`.
Catalogue: ht-con-clutching-construction-3. -/
theorem clutchingDisk_surjective (s : OnePoint ℂ) : ∃ b d, clutchingDisk b d = s := by
  induction s using OnePoint.rec with
  | infty => exact ⟨true, ⟨0, by simp⟩, by simp [clutchingDisk]⟩
  | coe w =>
    by_cases hw : ‖w‖ ≤ 1
    · exact ⟨false, ⟨w, by simpa using hw⟩, rfl⟩
    · have hw0 : w ≠ 0 := by rintro rfl; simp at hw
      refine ⟨true, ⟨(starRingEnd ℂ w)⁻¹, ?_⟩, ?_⟩
      · simp only [Metric.mem_closedBall, dist_zero_right, norm_inv, Complex.norm_conj]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hw))
      · simp [clutchingDisk, hw0]

/-- The gluing of `[E, f]`: over `z ∈ S¹`, the vector `v` in the `D₀` copy is the vector
`f(x, z) v` in the `D∞` copy.
Catalogue: ht-con-clutching-construction-3. -/
theorem clutchingMk_glue (f : ClutchingFunction R F E) (x : X) (z : Circle) (v : E x) :
    clutchingMk f (false, ⟨x, v⟩, circleToDisk z) =
      clutchingMk f (true, ⟨x, f.fiberEquiv (x, z) v⟩, circleToDisk z) := by
  have h0 : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hinv : (starRingEnd ℂ (z : ℂ))⁻¹ = z := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_inv, inv_inv]
  have key : ∀ (s₁ s₂ : OnePoint ℂ) (w₁ w₂ : E x), s₁ = s₂ → w₁ = w₂ →
      (⟨(x, s₁), w₁⟩ : TotalSpace F (ClutchedFiber f)) = ⟨(x, s₂), w₂⟩ := by
    rintro s₁ s₂ w₁ w₂ rfl rfl; rfl
  refine key _ _ _ _ ?_ (dif_pos (Circle.norm_coe z))
  show ((z : ℂ) : OnePoint ℂ) = if (z : ℂ) = 0 then ∞ else (((starRingEnd ℂ (z : ℂ))⁻¹ : ℂ) : _)
  rw [if_neg h0, hinv]

/-- Off the boundary circle the two copies are never identified: a point of the `D₀` copy with
`|z| < 1` is not a point of the `D∞` copy.
Catalogue: ht-con-clutching-construction-3. -/
theorem clutchingMk_false_ne_true (f : ClutchingFunction R F E) (p q : TotalSpace F E)
    (z w : Metric.closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ < 1) :
    clutchingMk f (false, p, z) ≠ clutchingMk f (true, q, w) := by
  intro h
  have h2 : clutchingDisk false z = clutchingDisk true w := congrArg (fun y => y.proj.2) h
  simp only [clutchingDisk] at h2
  split_ifs at h2 with hw
  · exact OnePoint.coe_ne_infty _ h2
  · have h3 := congrArg norm (OnePoint.coe_injective h2)
    rw [norm_inv, Complex.norm_conj] at h3
    have hw1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    have hw0 : 0 < ‖(w : ℂ)‖ := norm_pos_iff.2 hw
    have : 1 ≤ ‖(w : ℂ)‖⁻¹ := one_le_inv₀ hw0 |>.2 hw1
    linarith

/-- Identity clutching: when `f(x, z) = id`, `clutchingMk f` forgets which copy a point came from,
so `[E, 1]` is `E` pulled back to `X × S²` (Hatcher's example 1), as a set.
Catalogue: ht-con-clutching-construction-3. -/
theorem clutchingMk_of_fiberEquiv_eq_self (f : ClutchingFunction R F E)
    (hf : ∀ (p : X × Circle) (v : E p.1), f.fiberEquiv p v = v) (b : Bool)
    (q : TotalSpace F E) (z : Metric.closedBall (0 : ℂ) 1) :
    clutchingMk f (b, q, z) = ⟨(q.proj, clutchingDisk b z), q.2⟩ := by
  cases b
  · simp only [clutchingMk, hf]
    congr 1
    by_cases h : ‖(z : ℂ)‖ = 1
    · exact dif_pos h
    · exact dif_neg h
  · rfl

end Generalized

/-- The clutching function of `[1, zᵐ]` (`H⁻¹` for `m = -1`) is multiplication by `zᵐ`.
Catalogue: ht-def-negative-tensor-power-h-of-the-canonical-line-bundle-over-s. -/
theorem circlePowClutching_apply (m : ℤ) (x : Unit) (z : Circle) (v : ℂ) :
    ((circlePowClutching m).fiberEquiv (x, z) v : ℂ) = (z : ℂ) ^ m * v := by
  change ((z ^ m : Circle) : ℂ) • v = _
  simp

/-- In `H⁻¹ = [1, z⁻¹]` the vector `v` over `z ∈ ∂D₀` is the vector `z⁻¹ v` over `z ∈ ∂D∞`.
Catalogue: ht-def-negative-tensor-power-h-of-the-canonical-line-bundle-over-s. -/
theorem canonicalLineInv_glue (z : Circle) (v : ℂ) :
    clutchingMk (circlePowClutching (-1)) (false, ⟨(), v⟩, circleToDisk z) =
      clutchingMk (circlePowClutching (-1)) (true, ⟨(), (z : ℂ)⁻¹ * v⟩, circleToDisk z) := by
  rw [clutchingMk_glue, ← zpow_neg_one, ← circlePowClutching_apply (-1) () z v]

/-- The point `i ∈ S¹`. -/
noncomputable def circleI : Circle := Circle.exp (Real.pi / 2)

/-- `circleI` is `i`. -/
theorem coe_circleI : (circleI : ℂ) = Complex.I := by
  simp only [circleI, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

/-- In `H⁻¹` the vector `1` over `i ∈ ∂D₀` is `-i` over `∂D∞`, not `i` (which is its image in
`H = [1, z]`).
Catalogue: ht-def-negative-tensor-power-h-of-the-canonical-line-bundle-over-s. -/
theorem canonicalLineInv_glue_ne :
    clutchingMk (circlePowClutching (-1)) (false, ⟨(), 1⟩, circleToDisk circleI) ≠
      clutchingMk (circlePowClutching (-1)) (true, ⟨(), Complex.I⟩, circleToDisk circleI) := by
  rw [canonicalLineInv_glue, coe_circleI, mul_one, Complex.inv_I]
  intro h
  have h2 : (-Complex.I : ℂ) = Complex.I := TotalSpace.mk_inj.1 h
  have := congrArg Complex.im h2
  norm_num at this

section OperatorNorm

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] {E : X → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, Module ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [VectorBundle ℂ F E]

/-- A Hermitian metric scales by `|c|²`: `g(c v, c v) = |c|² g(v, v)`. -/
theorem HermitianMetric.inner_smul_smul (g : HermitianMetric F E) (x : X) (c : ℂ) (v : E x) :
    g.inner x (c • v) (c • v) = ‖c‖ ^ 2 * g.inner x v v := by
  have hI (u w : E x) : g.inner x (Complex.I • u) (Complex.I • w) = g.inner x u w := by
    have h := g.inner_I_smul_self x (u + w)
    simp only [smul_add, map_add, _root_.add_apply, g.inner_I_smul_self] at h
    have h1 := g.symm x (Complex.I • w) (Complex.I • u)
    have h2 := g.symm x w u
    linarith
  have h0 : g.inner x v (Complex.I • v) = 0 := by
    have h := hI v (Complex.I • v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, g.symm] at h
    linarith
  have hr (r : ℝ) (w : E x) : (r : ℂ) • w = r • w := algebraMap_smul ℂ r w
  have hc : c • v = c.re • v + c.im • (Complex.I • v) := by
    rw [← hr, ← hr, smul_smul, ← add_smul, Complex.re_add_im]
  have h0' : g.inner x (Complex.I • v) v = 0 := by rw [g.symm]; exact h0
  rw [hc, Complex.sq_norm, Complex.normSq_apply]
  simp only [map_add, map_smul, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    h0, h0', g.inner_I_smul_self]
  ring

/-- The endomorphism `c · id` has operator norm `|c|` once some fibre of `E` is nonzero.
Catalogue: ht-def-operator-norm. -/
theorem clutchingOpNorm_smul_id (g : HermitianMetric F E)
    (α : VectorBundleEnd ℂ F ((Prod.fst : X × Circle → X) *ᵖ E)) (c : ℂ)
    (hα : ∀ p : X × Circle, α.fiberMap p = c • LinearMap.id) (hE : ∃ (x : X) (v : E x), v ≠ 0) :
    clutchingOpNorm g α = ‖c‖ := by
  obtain ⟨x₀, v₀, hv₀⟩ := hE
  have hterm (p : X × Circle) (v : {v : E p.1 // g.inner p.1 v v = 1}) :
      Real.sqrt (g.inner p.1 (α.fiberMap p (v : E p.1)) (α.fiberMap p (v : E p.1))) = ‖c‖ := by
    rw [hα p]
    change Real.sqrt (g.inner p.1 (c • (v : E p.1)) (c • (v : E p.1))) = ‖c‖
    rw [HermitianMetric.inner_smul_smul, v.2, mul_one, Real.sqrt_sq (norm_nonneg c)]
  have hin (p : X × Circle) :
      (⨆ v : {v : E p.1 // g.inner p.1 v v = 1},
        Real.sqrt (g.inner p.1 (α.fiberMap p (v : E p.1)) (α.fiberMap p (v : E p.1)))) ≤ ‖c‖ :=
    Real.iSup_le (fun v => (hterm p v).le) (norm_nonneg c)
  have hpos : 0 < g.inner x₀ v₀ v₀ := g.pos x₀ v₀ hv₀
  let u : {v : E x₀ // g.inner x₀ v v = 1} :=
    ⟨(Real.sqrt (g.inner x₀ v₀ v₀))⁻¹ • v₀, by
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']⟩
  have hbdd (p : X × Circle) : BddAbove (Set.range fun v : {v : E p.1 // g.inner p.1 v v = 1} =>
      Real.sqrt (g.inner p.1 (α.fiberMap p (v : E p.1)) (α.fiberMap p (v : E p.1)))) :=
    ⟨‖c‖, by rintro _ ⟨v, rfl⟩; exact (hterm p v).le⟩
  unfold clutchingOpNorm
  refine le_antisymm (Real.iSup_le hin (norm_nonneg c)) ?_
  refine le_ciSup_of_le ⟨‖c‖, by rintro _ ⟨p, rfl⟩; exact hin p⟩ (x₀, 1) ?_
  exact (hterm (x₀, 1) u).symm.le.trans (le_ciSup (hbdd (x₀, 1)) u)

/-- An endomorphism that is zero on every fibre has operator norm `0`.
Catalogue: ht-def-operator-norm. -/
theorem clutchingOpNorm_of_fiberMap_zero (g : HermitianMetric F E)
    (α : VectorBundleEnd ℂ F ((Prod.fst : X × Circle → X) *ᵖ E))
    (h : ∀ p : X × Circle, α.fiberMap p = 0) : clutchingOpNorm g α = 0 := by
  unfold clutchingOpNorm
  refine le_antisymm (Real.iSup_le (fun p => Real.iSup_le (fun v => ?_) le_rfl) le_rfl)
    (Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.sqrt_nonneg _)
  rw [h p]
  change Real.sqrt (g.inner p.1 0 0) ≤ 0
  simp

end OperatorNorm

section Inhabitants

variable {X : Type*} [TopologicalSpace X]

/-- Multiplying the fibres of the trivial line bundle `X × ℂ` by a continuous `c(x)` is
continuous. -/
theorem continuous_trivialSmul (c : X → ℂ) (hc : Continuous c) :
    Continuous fun x : TotalSpace ℂ (Trivial X ℂ) =>
      TotalSpace.mk' ℂ (E := Trivial X ℂ) x.proj (c x.proj • x.snd) := by
  have h := (Trivial.homeomorphProd X ℂ).continuous
  refine (Trivial.homeomorphProd X ℂ).isInducing.continuous_iff.2 ?_
  exact (continuous_fst.comp h).prodMk
    ((hc.comp (continuous_fst.comp h)).mul (continuous_snd.comp h))

/-- The endomorphism `v ↦ c(x) v` of the trivial line bundle `X × ℂ`, `c` continuous. -/
def trivialSmulEnd (c : X → ℂ) (hc : Continuous c) : VectorBundleEnd ℂ ℂ (Trivial X ℂ) where
  fiberMap b := LinearMap.lsmul ℂ ℂ (c b)
  continuous_toFun := continuous_trivialSmul c hc

/-- Multiplying the fibre of `(X × ℂ) × S¹` by a continuous `c(x, z)` is continuous. -/
theorem continuous_pullbackSmul (c : X × Circle → ℂ) (hc : Continuous c) :
    Continuous fun x : TotalSpace ℂ ((Prod.fst : X × Circle → X) *ᵖ (Trivial X ℂ)) =>
      TotalSpace.mk' ℂ (E := (Prod.fst : X × Circle → X) *ᵖ (Trivial X ℂ)) x.proj
        (c x.proj • x.snd) := by
  have hs : Continuous fun x : TotalSpace ℂ ((Prod.fst : X × Circle → X) *ᵖ
      (Trivial X ℂ)) => (x.snd : ℂ) := continuous_snd.comp
    ((Trivial.homeomorphProd X ℂ).continuous.comp (Pullback.continuous_lift ℂ _ _))
  refine (inducing_pullbackTotalSpaceEmbedding ℂ _ _).continuous_iff.2 ?_
  exact (Pullback.continuous_proj ℂ _ _).prodMk
    ((Trivial.homeomorphProd X ℂ).symm.continuous.comp
    ((continuous_fst.comp (Pullback.continuous_proj ℂ _ _)).prodMk
      ((hc.comp (Pullback.continuous_proj ℂ _ _)).mul hs)))

/-- The clutching function `v ↦ c(x, z) v` of `X × ℂ`, `c` continuous and nowhere zero. -/
noncomputable def trivialSmulClutching (c : X × Circle → ℂ) (hc : Continuous c)
    (h0 : ∀ p, c p ≠ 0) : ClutchingFunction ℂ ℂ (Trivial X ℂ) where
  fiberEquiv p :=
    { toFun := fun v => c p • v
      invFun := fun v => (c p)⁻¹ • v
      map_add' := fun v w => smul_add _ v w
      map_smul' := fun a v => smul_comm _ a v
      left_inv := fun v => inv_smul_smul₀ (h0 p) v
      right_inv := fun v => smul_inv_smul₀ (h0 p) v }
  continuous_toFun := continuous_pullbackSmul c hc
  continuous_invFun := continuous_pullbackSmul _ (hc.inv₀ h0)

/-- Laurent coefficients of `ℓ(x, z) = x z⁻¹ + 3 + z` over `S¹`. -/
noncomputable def laurentCoeffFn (i : ℤ) (x : Circle) : ℂ :=
  if i = -1 then (x : ℂ) else if i = 0 then 3 else 1

/-- The Laurent coefficients of `x z⁻¹ + 3 + z` are continuous in `x`. -/
theorem continuous_laurentCoeffFn (i : ℤ) : Continuous (laurentCoeffFn i) := by
  unfold laurentCoeffFn; split_ifs <;> fun_prop

/-- `a + 3 + b ≠ 0` when `|a|, |b| ≤ 1`. -/
theorem norm_add_three_ne_zero {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : a + 3 + b ≠ 0 := by
  intro h
  have : (3 : ℂ) = -(a + b) := by linear_combination h
  have h3 : ‖(3 : ℂ)‖ ≤ 2 := by
    rw [this, norm_neg]; exact (norm_add_le a b).trans (by linarith)
  norm_num at h3

/-- `ℓ(x, z) = x z⁻¹ + 3 + z` on the trivial line bundle over `S¹` is a Laurent clutching function
of degree 1 (invertible since `|x z⁻¹ + z| ≤ 2 < 3`).
Catalogue: ht-def-laurent-polynomial-clutching-function. -/
theorem nonempty_laurentClutchingFunction_circle :
    Nonempty (LaurentClutchingFunction ℂ (Trivial Circle ℂ) 1) := ⟨{
  toClutchingFunction := trivialSmulClutching
    (fun p => (p.1 : ℂ) * ((p.2⁻¹ : Circle) : ℂ) + 3 + (p.2 : ℂ)) (by fun_prop)
    (fun p => norm_add_three_ne_zero (by simp [Circle.norm_coe]) (Circle.norm_coe p.2).le)
  coeff := fun i => trivialSmulEnd (laurentCoeffFn i) (continuous_laurentCoeffFn i)
  fiberEquiv_apply := fun x z v => by
    rw [Finset.sum_coe_sort (Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ))
      (fun i => ((z : ℂ) ^ i) • (trivialSmulEnd (laurentCoeffFn i)
        (continuous_laurentCoeffFn i)).fiberMap x v)]
    rw [show Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} by decide]
    simp [trivialSmulClutching, trivialSmulEnd, laurentCoeffFn]
    show (_ : ℂ) * (v : ℂ) = _
    ring }⟩

/-- `q(x, z) = 3 + x z` on the trivial line bundle over `S¹` is a polynomial clutching function
of degree 1 (invertible since `|x z| = 1 < 3`).
Catalogue: ht-def-polynomial-clutching-function. -/
theorem nonempty_polynomialClutchingFunction_circle :
    Nonempty (PolynomialClutchingFunction ℂ (Trivial Circle ℂ) 1) := ⟨{
  toClutchingFunction := trivialSmulClutching (fun p => 3 + (p.1 : ℂ) * (p.2 : ℂ)) (by fun_prop)
    (fun p => by
      simpa using norm_add_three_ne_zero (a := 0) (b := (p.1 : ℂ) * p.2) (by simp)
        (by simp [Circle.norm_coe]))
  coeff := ![trivialSmulEnd (fun _ => 3) continuous_const,
    trivialSmulEnd (fun x => (x : ℂ)) (by fun_prop)]
  fiberEquiv_apply := fun x z v => by
    simp [Fin.sum_univ_two, trivialSmulClutching, trivialSmulEnd]
    show (_ : ℂ) * (v : ℂ) = _
    ring }⟩

/-- The source's `H⁻¹ = [1, z⁻¹]` (over a point) is a Laurent clutching function of degree 1.
Catalogue: ht-def-laurent-polynomial-clutching-function. -/
theorem nonempty_laurentClutchingFunction_canonicalLineInv :
    Nonempty (LaurentClutchingFunction ℂ (Trivial Unit ℂ) 1) := ⟨{
  toClutchingFunction := circlePowClutching (-1)
  coeff := fun i => trivialSmulEnd (fun _ => if (i : ℤ) = -1 then 1 else 0) continuous_const
  fiberEquiv_apply := fun x z v => by
    rw [Finset.sum_coe_sort (Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ))
      (fun i => ((z : ℂ) ^ i) • (trivialSmulEnd (fun _ => if i = -1 then (1 : ℂ) else 0)
        continuous_const).fiberMap x v)]
    rw [show Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} by decide]
    change ((z ^ (-1 : ℤ) : Circle) : ℂ) • v = _
    simp [trivialSmulEnd] }⟩

/-- The source's `H = [1, z]` (over a point) is a polynomial clutching function of degree 1.
Catalogue: ht-def-polynomial-clutching-function. -/
theorem nonempty_polynomialClutchingFunction_canonicalLine :
    Nonempty (PolynomialClutchingFunction ℂ (Trivial Unit ℂ) 1) := ⟨{
  toClutchingFunction := circlePowClutching 1
  coeff := ![trivialSmulEnd (fun _ => 0) continuous_const,
    trivialSmulEnd (fun _ => 1) continuous_const]
  fiberEquiv_apply := fun x z v => by
    change ((z ^ (1 : ℤ) : Circle) : ℂ) • v = _
    simp [Fin.sum_univ_two, trivialSmulEnd] }⟩

/-- The clutching function `z` of `H = [1, z]` (over a point) is linear: `z = 1 · z + 0`.
Catalogue: ht-def-linear-clutching-function. -/
theorem exists_linearClutchingFunction_circlePow_one :
    ∃ L : LinearClutchingFunction ℂ (Trivial Unit ℂ),
      L.toClutchingFunction = circlePowClutching 1 := ⟨{
  toClutchingFunction := circlePowClutching 1
  a := trivialSmulEnd (fun _ => 1) continuous_const
  b := trivialSmulEnd (fun _ => 0) continuous_const
  fiberEquiv_apply := fun x z v => by
    change ((z ^ (1 : ℤ) : Circle) : ℂ) • v = _
    simp [trivialSmulEnd] }, rfl⟩

end Inhabitants

section Degenerate

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace F E)]

/-- A Laurent clutching function of degree `0` is its coefficient `a₀`, constant in `z`.
Catalogue: ht-def-laurent-polynomial-clutching-function. -/
theorem laurent_degree_zero (ℓ : LaurentClutchingFunction F E 0) (x : X) (z : Circle) (v : E x) :
    ℓ.toClutchingFunction.fiberEquiv (x, z) v = (ℓ.coeff ⟨0, by simp⟩).fiberMap x v := by
  rw [ℓ.fiberEquiv_apply]
  have : (Finset.univ : Finset (Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ))) =
      {⟨0, by simp⟩} := by
    ext ⟨i, hi⟩; simp at hi ⊢; omega
  rw [this, Finset.sum_singleton]; simp; rfl

/-- A polynomial clutching function of degree `≤ 0` is its coefficient `a₀`, constant in `z`.
Catalogue: ht-def-polynomial-clutching-function. -/
theorem polynomial_degree_zero (q : PolynomialClutchingFunction F E 0) (x : X) (z : Circle)
    (v : E x) : q.toClutchingFunction.fiberEquiv (x, z) v = (q.coeff 0).fiberMap x v := by
  rw [q.fiberEquiv_apply]; simp; rfl

/-- `a = b = 0` gives a linear clutching function only on the zero bundle.
Catalogue: ht-def-linear-clutching-function. -/
theorem linear_zero (L : LinearClutchingFunction F E) (ha : ∀ x, L.a.fiberMap x = 0)
    (hb : ∀ x, L.b.fiberMap x = 0) (x : X) : Subsingleton (E x) := by
  refine ⟨fun v w => (L.toClutchingFunction.fiberEquiv (x, 1)).injective ?_⟩
  rw [L.fiberEquiv_apply, L.fiberEquiv_apply]; simp [ha, hb]; rfl

end Degenerate

end Bundle
