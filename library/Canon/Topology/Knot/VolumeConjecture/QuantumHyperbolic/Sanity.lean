import Canon.Topology.Knot.VolumeConjecture.QuantumHyperbolic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section

open Complex Filter Topology
open scoped Manifold
open scoped MatrixGroups Matrix Real

/-- `ev_n(z - q_n) = 1`: at a simple zero the evaluation is the leading Laurent coefficient, not
the value `0`. -/
theorem evalAtRootOfUnity_sub_self (n : ℕ) :
    Complex.evalAtRootOfUnity n (fun z => z - expPrimitiveRoot n) = 1 := by
  classical
  rw [Complex.evalAtRootOfUnity, meromorphicTrailingCoeffAt_id_sub_const, if_pos rfl]

/-- If `f` is holomorphic and nonzero at `q_n` then `ev_n(f) = f(q_n)`. -/
theorem evalAtRootOfUnity_of_ne_zero (n : ℕ) (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f (expPrimitiveRoot n)) (h : f (expPrimitiveRoot n) ≠ 0) :
    Complex.evalAtRootOfUnity n f = f (expPrimitiveRoot n) :=
  hf.meromorphicTrailingCoeffAt_of_ne_zero h

/-- `ev_n` of a constant is the constant. -/
theorem evalAtRootOfUnity_const (n : ℕ) (c : ℂ) :
    Complex.evalAtRootOfUnity n (fun _ => c) = c :=
  meromorphicTrailingCoeffAt_const

/-- A D-tetrahedron's cocycle is trivial on the degenerate edge `j → j`. -/
theorem DTetrahedron.cocycle_self' (T : DTetrahedron) (j : Fin 4) : T.cocycle j j = 1 := by
  simpa using T.cocycle_mul j j j

/-- The integral charge `c(02) = c(13) = 1`, `c(01) = c(23) = c(03) = c(12) = 0`; both tetrahedra of
the D-triangulation of the unknot in `S³` by the double of `Δ³` carry it (see the witness module).
-/
def IntegralCharge.diag02 : IntegralCharge where
  toFun j k := if j ≠ k ∧ ((j : ℕ) + k = 2 ∨ (j : ℕ) + k = 4) then 1 else 0
  symm := by decide
  diag := by decide
  opposite := by decide
  sum_eq_one := by decide

/-- The unipotent element `[[1, a], [0, 1]]` of the Borel subgroup `B ⊂ SL(2, ℂ)`. -/
def DTetrahedron.unipotent (a : ℂ) : SL(2, ℂ) :=
  ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem DTetrahedron.unipotent_mul (a b : ℂ) :
    DTetrahedron.unipotent a * DTetrahedron.unipotent b = DTetrahedron.unipotent (a + b) := by
  ext i j
  change (!![1, a; 0, 1] * !![1, b; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) i j = !![1, a + b; 0, 1] i j
  rw [Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- The heights `0, 1, i, -1` of the vertices of the standard D-tetrahedron. -/
def DTetrahedron.standardHeight : Fin 4 → ℂ := ![0, 1, I, -1]

theorem DTetrahedron.standardHeight_injective :
    Function.Injective DTetrahedron.standardHeight := by
  intro j k h
  fin_cases j <;> fin_cases k <;>
    simp_all [DTetrahedron.standardHeight, Complex.ext_iff] <;> norm_num at h

/-- A D-tetrahedron: the full unipotent `B`-cocycle `z j k = [[1, h j - h k], [0, 1]]` for the
heights `h = (0, 1, i, -1)`, charged by `IntegralCharge.diag02`. Its idealization has the
non-concyclic ideal vertices `0, -1, -i, 1`. -/
def DTetrahedron.standard : DTetrahedron where
  cocycle j k := DTetrahedron.unipotent (standardHeight j - standardHeight k)
  lower_eq_zero j k := by simp [DTetrahedron.unipotent]
  cocycle_mul j k l := by rw [DTetrahedron.unipotent_mul, sub_add_sub_cancel]
  full j k hjk := by
    simpa [DTetrahedron.unipotent, sub_eq_zero] using
      fun h => hjk (standardHeight_injective h)
  charge := IntegralCharge.diag02

/-- `ω = exp(πi/3)`, the shape of the regular ideal tetrahedron. -/
def ChargedIdealTetrahedron.regularShape : ℂ := exp (↑(Real.pi / 3) * I)

theorem ChargedIdealTetrahedron.regularShape_ne_zero :
    ChargedIdealTetrahedron.regularShape ≠ 0 := exp_ne_zero _

theorem ChargedIdealTetrahedron.regularShape_ne_one :
    ChargedIdealTetrahedron.regularShape ≠ 1 := fun h => by
  have := congrArg re h
  rw [ChargedIdealTetrahedron.regularShape, exp_ofReal_mul_I_re, Real.cos_pi_div_three] at this
  norm_num at this

/-- The regular ideal tetrahedron with vertices `∞, 0, 1, exp(πi/3)`, charged by
`IntegralCharge.diag02`. -/
def ChargedIdealTetrahedron.regular : ChargedIdealTetrahedron where
  vertex := ![![1, 0], ![0, 1], ![1, 1], ![regularShape, 1]]
  vertex_ne j k hjk := by
    have h0 := regularShape_ne_zero
    have h1 : 1 - regularShape ≠ 0 := sub_ne_zero.2 regularShape_ne_one.symm
    have h1' : regularShape - 1 ≠ 0 := sub_ne_zero.2 regularShape_ne_one
    fin_cases j <;> fin_cases k <;> simp_all [BlochGroup.det2]
  charge := IntegralCharge.diag02

/-- The regular ideal tetrahedron has modulus `exp(πi/3)`. -/
theorem ChargedIdealTetrahedron.regular_modulus :
    ChargedIdealTetrahedron.regular.modulus = ChargedIdealTetrahedron.regularShape := by
  simp [ChargedIdealTetrahedron.modulus, ChargedIdealTetrahedron.regular, BlochGroup.crossRatio,
    BlochGroup.det2]

/-- The integral charge `1` on the edge `{0, a + 1}` and on its opposite edge, `0` elsewhere. -/
def IntegralCharge.onPair (a : Fin 3) : IntegralCharge where
  toFun j k := if j ≠ k ∧ (({j, k} : Finset (Fin 4)) = {0, a.succ} ∨
    ({j, k} : Finset (Fin 4)) = ({0, a.succ} : Finset (Fin 4))ᶜ) then 1 else 0
  symm := by revert a; decide
  diag := by revert a; decide
  opposite := by revert a; decide
  sum_eq_one := by revert a; decide

/-- The charges of a 2-3 transit with two-tetrahedron side `{0, 1}` (local labels): `c(03) = 1` on
face `0`, `c(02) = 1` on faces `1, 2`, `c(01) = 1` on faces `3, 4`. -/
def IntegralCharge.transitExample : Fin 5 → IntegralCharge :=
  ![onPair 2, onPair 1, onPair 1, onPair 0, onPair 0]

/-- The local label in face `k` of the vertex `a ≠ k` of `Δ⁴`. -/
def IntegralCharge.faceLabel (k a : Fin 5) : Fin 4 :=
  ⟨(if (a : ℕ) < k then (a : ℕ) else (a : ℕ) - 1) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- `IntegralCharge.transitExample` is a charged 2-3 transit: every edge other than `{0, 1}` has the
same total charge on both sides, and the central edge `{0, 1}` has total charge `2`. -/
theorem IntegralCharge.isTransit_transitExample : IntegralCharge.IsTransit 0 1 transitExample :=
  ⟨by decide, fun k a b => (transitExample k).toFun (faceLabel k a) (faceLabel k b),
    by decide +kernel, by decide +kernel⟩

/-- Charged 2-3 transits exist, so the relations of `P(D)` and `P(I)` are not vacuous. -/
theorem IntegralCharge.exists_isTransit : ∃ i j c, IntegralCharge.IsTransit i j c :=
  ⟨0, 1, _, isTransit_transitExample⟩

/-- Moving the vertices of a charged ideal tetrahedron by `g ∈ SL(2, ℂ)` and rescaling each of them
does not change its class in the enriched Bloch group `P(I)`. -/
theorem EnrichedBlochGroup.mk_single_eq_of_congruent (T T' : ChargedIdealTetrahedron)
    (g : SL(2, ℂ)) (c : Fin 4 → ℂˣ) (hc : T'.charge = T.charge)
    (hv : ∀ j, T'.vertex j = (c j : ℂ) • (g.1 *ᵥ T.vertex j)) :
    (QuotientAddGroup.mk (Finsupp.single T' 1) : EnrichedBlochGroup) =
      QuotientAddGroup.mk (Finsupp.single T 1) :=
  (QuotientAddGroup.eq_iff_sub_mem).2 <|
    AddSubgroup.subset_closure <| Or.inl ⟨T, T', ⟨hc, g, c, hv⟩, rfl⟩

/-- The idealization `F_b` of the standard D-tetrahedron (heights `0, 1, i, -1`) has the ideal
vertices `z(0, j) · 0 = 0, -1, -i, 1` and modulus `1 - i`: the cross-ratio
`(i · (-2)) / ((-1)(-1 + i))`. -/
theorem DTetrahedron.standard_idealize_modulus :
    DTetrahedron.standard.idealize.modulus = 1 - I := by
  have hv : DTetrahedron.standard.idealize.vertex =
      ![![0, 1], ![-1, 1], ![-I, 1], ![1, 1]] := by
    funext j a
    fin_cases j <;> fin_cases a <;>
      simp [DTetrahedron.idealize, ChargedIdealTetrahedron.ofSL, DTetrahedron.standard,
        DTetrahedron.unipotent, DTetrahedron.standardHeight]
  have h : (1 : ℂ) - I ≠ 0 := by simp [sub_eq_zero, Complex.ext_iff]
  rw [ChargedIdealTetrahedron.modulus, hv, BlochGroup.crossRatio, div_eq_iff (by
    simp [BlochGroup.det2]; simpa [sub_eq_add_neg, add_comm] using h)]
  simp [BlochGroup.det2]
  ring_nf
  rw [I_sq]
  ring

/-- The filter `N, k → ∞`, `N/k → a` on `ℕ × ℕ` is non-trivial for `a > 0`. -/
theorem ColoredJones.neBot_limitFilter {a : ℝ} (ha : 0 < a) :
    (comap (fun p : ℕ × ℕ => (p.1 : ℝ) / p.2) (𝓝 a) ⊓ atTop).NeBot := by
  have h1 : Tendsto (fun m : ℕ => ((⌈a * m⌉₊ : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 a) :=
    (tendsto_nat_ceil_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun m : ℕ => ⌈a * m⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have h3 : Tendsto (fun m : ℕ => (⌈a * m⌉₊, m))
      atTop (comap (fun p : ℕ × ℕ => (p.1 : ℝ) / p.2) (𝓝 a) ⊓ atTop) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 h1, ?_⟩
    rw [← prod_atTop_atTop_eq]
    exact h2.prodMk tendsto_id
  exact h3.neBot

/-- For `J_N = e^N`, `l(a) = e^{-1}` at every `a > 0`. -/
theorem ColoredJones.longitudeFunction_exp {a : ℝ} (ha : 0 < a) :
    ColoredJones.longitudeFunction (fun N _ => exp N) a = exp (-1) := by
  have := neBot_limitFilter ha
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun p => ?_)
  push_cast
  rw [← Complex.exp_sub]
  ring_nf

/-- For `J_N = (-1)^N`, `l(a) = -1` at every `a > 0`: the phase survives (Gukov's `l(1) = -1`). -/
theorem ColoredJones.longitudeFunction_neg_one_pow {a : ℝ} (ha : 0 < a) :
    ColoredJones.longitudeFunction (fun N _ => (-1) ^ N) a = -1 := by
  have := neBot_limitFilter ha
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun p => ?_)
  show (-1 : ℂ) = (-1) ^ p.1 / (-1) ^ (p.1 + 1)
  rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero _ (by norm_num))]
  norm_num

section KnotLongitude

open LaurentPolynomial

/-- A ring map carries a balanced integer to the balanced integer of the image unit. -/
theorem RingHom.map_balancedInt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Rˣ)
    (i : ℤ) : f (balancedInt v i) = balancedInt (Units.map f.toMonoidHom v) i := by
  simp only [balancedInt, map_mul, map_intCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_zpow]
  rfl

/-- A Laurent polynomial evaluated at `A = e^w` is an entire function of `w`. -/
theorem LaurentPolynomial.differentiable_eval₂_exp (P : ℤ[T;T⁻¹]) :
    Differentiable ℂ fun w => eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp w) (exp_ne_zero w)) P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T n a =>
    have : (fun w => eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp w) (exp_ne_zero w)) (C a * T n)) =
        fun w => (a : ℂ) * exp (n * w) := by
      funext w
      simp [eval₂_T, exp_int_mul]
    rw [this]
    exact (differentiable_exp.comp (differentiable_id.const_mul _)).const_mul _

/-- `[N]` at `A = 1` is `N`. -/
theorem LaurentPolynomial.eval₂_exp_zero_balancedInt (N : ℕ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp 0) (exp_ne_zero 0))
      (balancedInt (isUnit_T 2 : IsUnit (T 2 : ℤ[T;T⁻¹])).unit N) = N := by
  rw [RingHom.map_balancedInt]
  have : Units.map (eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp 0) (exp_ne_zero 0))).toMonoidHom
      (isUnit_T 2 : IsUnit (T 2 : ℤ[T;T⁻¹])).unit = 1 := by
    ext; simp [eval₂_T]
  rw [this]
  have h := Int.sign_mul_natAbs (N : ℤ)
  rw [Int.natAbs_natCast] at h
  simp only [balancedInt, one_zpow, Units.val_one, Finset.sum_const, Finset.card_range,
    Int.natAbs_natCast, nsmul_eq_mul, mul_one]
  exact_mod_cast h

/-- For `N ≥ 1`, the zeros of `w ↦ [N](e^w)` are isolated. -/
theorem LaurentPolynomial.eventually_eval₂_exp_balancedInt_ne_zero {N : ℕ} (hN : N ≠ 0)
    (w₀ : ℂ) : ∀ᶠ w in 𝓝[≠] w₀, eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp w) (exp_ne_zero w))
      (balancedInt (isUnit_T 2 : IsUnit (T 2 : ℤ[T;T⁻¹])).unit N) ≠ 0 := by
  have hd := differentiable_eval₂_exp (balancedInt (isUnit_T 2 : IsUnit (T 2 : ℤ[T;T⁻¹])).unit N)
  refine ((hd.analyticAt w₀).eventually_eq_zero_or_eventually_ne_zero).resolve_left fun h => ?_
  have han : AnalyticOnNhd ℂ _ Set.univ := fun w _ => hd.analyticAt w
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ w₀) h (Set.mem_univ 0)
  simp only [Pi.zero_apply, eval₂_exp_zero_balancedInt, Nat.cast_eq_zero] at this
  exact hN this

/-- The limit of `([N] P)(e^w) / [N](e^w)` at `w₀` is `P(e^{w₀})`, also where `[N](e^{w₀}) = 0`. -/
theorem LaurentPolynomial.limUnder_eval₂_exp_balancedInt_mul_div {N : ℕ} (hN : N ≠ 0)
    (P : ℤ[T;T⁻¹]) (w₀ : ℂ) :
    limUnder (𝓝[≠] w₀) (fun w =>
      eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp w) (exp_ne_zero w))
        (balancedInt (isUnit_T 2 : IsUnit (T 2 : ℤ[T;T⁻¹])).unit N * P) /
      eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp w) (exp_ne_zero w))
        (balancedInt (isUnit_T 2 : IsUnit (T 2 : ℤ[T;T⁻¹])).unit N)) =
      eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp w₀) (exp_ne_zero w₀)) P := by
  refine Tendsto.limUnder_eq ?_
  refine ((differentiable_eval₂_exp P).continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_eval₂_exp_balancedInt_ne_zero hN w₀] with w hw
  rw [map_mul, mul_div_cancel_left₀ _ hw]

/-- `limUnder` only sees a function eventually. -/
theorem Filter.limUnder_congr_of_eventuallyEq {α β : Type*} [TopologicalSpace β] [Nonempty β]
    {F : Filter α} {f g : α → β} (h : f =ᶠ[F] g) : limUnder F f = limUnder F g := by
  unfold limUnder
  rw [map_congr h]

/-- If `J_{K,N} = [N] P_N` for every `N`, then `l(a)` is the ratio limit of the family
`P_N(A)`, `A = e^{-(log q)/4}` (`q = A⁻⁴`): the normalisation divides before evaluating. -/
theorem FramedLink.longitudeFunction_of_eq_balancedInt_mul (K : FramedLink (ℝ × ℝ × ℝ))
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
        // euclideanChart ∈ SkeinCube.orientedCharts o})
    (fr : {fr : K.ι → ℤ // ∀ k, K.IsFramingNumber k (fr k)}) (P : ℕ → ℤ[T;T⁻¹])
    (hK : ∀ N : ℕ, K.coloredJonesUniform o fr N =
      balancedInt (isUnit_T 2 : IsUnit (T 2 : ℤ[T;T⁻¹])).unit N * P N) (a : ℝ) :
    K.longitudeFunction o fr a = ColoredJones.longitudeFunction (fun N q =>
      eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (-log q / 4)) (exp_ne_zero _)) (P N)) a := by
  simp only [FramedLink.longitudeFunction, ColoredJones.longitudeFunction, hK]
  refine Filter.limUnder_congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ p : ℕ × ℕ in comap (fun p : ℕ × ℕ => (p.1 : ℝ) / p.2) (𝓝 a) ⊓ atTop, 1 ≤ p.1 :=
    (inf_le_right : _ ≤ atTop) (eventually_ge_atTop (1, 0) |>.mono fun p hp => hp.1)
  filter_upwards [h1] with p hp
  rw [limUnder_eval₂_exp_balancedInt_mul_div (by omega),
    limUnder_eval₂_exp_balancedInt_mul_div (by omega)]

/-- Gukov's normalisation: a link whose colored Jones polynomial is the unknot's,
`J_{K,N} = [N]`, has `l(a) = 1` at every `a > 0`, also at `a = 1`, where `[N](A) = 0` at
`N = k` (a quotient of the values would be `0 / 0` there). -/
theorem FramedLink.longitudeFunction_eq_one (K : FramedLink (ℝ × ℝ × ℝ))
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
        // euclideanChart ∈ SkeinCube.orientedCharts o})
    (fr : {fr : K.ι → ℤ // ∀ k, K.IsFramingNumber k (fr k)})
    (hK : ∀ N : ℕ, K.coloredJonesUniform o fr N =
      balancedInt (isUnit_T 2 : IsUnit (T 2 : ℤ[T;T⁻¹])).unit N) {a : ℝ} (ha : 0 < a) :
    K.longitudeFunction o fr a = 1 := by
  rw [K.longitudeFunction_of_eq_balancedInt_mul o fr (fun _ => 1) (fun N => by rw [hK, mul_one])]
  have := ColoredJones.neBot_limitFilter ha
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun p => ?_)
  simp

/-- The unknot, with its colored Jones polynomial `J_{U,N} = [N]` (the identity recorded
on `FramedLink.coloredJonesUniform`, granted here), has `l(1) = 1`. -/
theorem FramedLink.longitudeFunction_unknot_one
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
        // euclideanChart ∈ SkeinCube.orientedCharts o})
    (fr : {fr : FramedLink.unknot.ι → ℤ // ∀ k, FramedLink.unknot.IsFramingNumber k (fr k)})
    (hU : ∀ N : ℕ, FramedLink.unknot.coloredJonesUniform o fr N =
      balancedInt (isUnit_T 2 : IsUnit (T 2 : ℤ[T;T⁻¹])).unit N) :
    FramedLink.unknot.longitudeFunction o fr 1 = 1 :=
  FramedLink.unknot.longitudeFunction_eq_one o fr hU one_pos

/-- The variable is `q = A⁻⁴` (Jones's `t`) and the ratio is `J'_N / J'_{N+1}`: for
`J_{K,N} = [N] A^{4N²}` (so `J'_N(q) = q^{-N²}`), `l(a) = e^{4πia}` at every `a > 0` (the mirror
reading `q = A⁴` gives `e^{-4πia}`, the inverted ratio the same). -/
theorem FramedLink.longitudeFunction_eq_exp (K : FramedLink (ℝ × ℝ × ℝ))
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
        // euclideanChart ∈ SkeinCube.orientedCharts o})
    (fr : {fr : K.ι → ℤ // ∀ k, K.IsFramingNumber k (fr k)})
    (hK : ∀ N : ℕ, K.coloredJonesUniform o fr N =
      balancedInt (isUnit_T 2 : IsUnit (T 2 : ℤ[T;T⁻¹])).unit N * T (4 * (N : ℤ) ^ 2))
    {a : ℝ} (ha : 0 < a) :
    K.longitudeFunction o fr a = exp (4 * π * I * a) := by
  rw [K.longitudeFunction_of_eq_balancedInt_mul o fr _ hK]
  have := ColoredJones.neBot_limitFilter ha
  set F := comap (fun p : ℕ × ℕ => (p.1 : ℝ) / p.2) (𝓝 a) ⊓ atTop
  have hsnd : Tendsto (fun p : ℕ × ℕ => p.2) F atTop := by
    refine (tendsto_snd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop).mono_left ?_
    rw [prod_atTop_atTop_eq]; exact inf_le_right
  have hq : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) / p.2) F (𝓝 a) :=
    tendsto_comap.mono_left inf_le_left
  have hk : Tendsto (fun p : ℕ × ℕ => 1 / (p.2 : ℝ)) F (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hsnd
  have hlim : Tendsto (fun p : ℕ × ℕ =>
      exp (2 * π * I * ((2 * ((p.1 : ℝ) / p.2) + 1 / (p.2 : ℝ) : ℝ) : ℂ))) F
      (𝓝 (exp (2 * π * I * ((2 * a + 0 : ℝ) : ℂ)))) :=
    (continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousAt.tendsto.comp
      ((hq.const_mul 2).add hk)
  have hval : exp (2 * π * I * ((2 * a + 0 : ℝ) : ℂ)) = exp (4 * π * I * a) := by
    push_cast; ring_nf
  rw [hval] at hlim
  refine Tendsto.limUnder_eq (hlim.congr' ?_)
  filter_upwards [hsnd.eventually (eventually_ge_atTop 2)] with p hp
  have him : (2 * π * I / (p.2 : ℂ)).im = 2 * π / p.2 := by
    rw [show (2 * π * I / (p.2 : ℂ)) = ((2 * π / p.2 : ℝ) : ℂ) * I by push_cast; ring]
    simp
  have hlog : log (expPrimitiveRoot p.2) = 2 * π * I / p.2 := by
    have hp' : (2 : ℝ) ≤ p.2 := by exact_mod_cast hp
    rw [expPrimitiveRoot, log_exp]
    · rw [him]
      exact lt_of_lt_of_le (neg_neg_of_pos Real.pi_pos) (by positivity)
    · rw [him, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  simp only [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← exp_int_mul, ← exp_sub, hlog]
  congr 1
  have : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (show p.2 ≠ 0 by omega)
  push_cast
  field_simp
  ring

end KnotLongitude

namespace DTriangulation

/-- The face pairing of the double of `Δ³`: face `a` of one copy is glued to face `a` of the other
copy by the identity on vertex labels. Its glued space is `S³`. -/
def doubleGluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap _ := 1
  partner_partner f := by simp
  partner_ne f := by
    obtain ⟨t, a⟩ := f
    fin_cases t <;> simp
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- The barycentric coordinates are well defined on the double: gluing is the identity on them. -/
def doubleCoords : doubleGluing.space → Fin 4 → ℝ :=
  Quot.lift (fun x => (x.2 : Fin 4 → ℝ)) fun _ _ ⟨_, _, _, hy⟩ => funext fun c => (hy c).symm

theorem doubleGluing_vertex_ne (t : Fin 2) (j k : Fin 4) (h : j ≠ k) :
    doubleGluing.vertex t j ≠ doubleGluing.vertex t k := fun e => by
  have := congrFun (congrArg doubleCoords e) j
  simp [doubleCoords, TetrahedralGluing.vertex, h.symm] at this

theorem exists_ne_ne_fin_four : ∀ j k : Fin 4, ∃ a, j ≠ a ∧ k ≠ a := by decide

/-- On the double, the vertices of both copies with the same label are the same point. -/
theorem doubleGluing_vertex_eq_iff (t t' : Fin 2) (j j' : Fin 4) :
    doubleGluing.vertex t j = doubleGluing.vertex t' j' ↔ j = j' := by
  constructor
  · intro e
    have := congrFun (congrArg doubleCoords e) j
    by_contra h
    simp [doubleCoords, TetrahedralGluing.vertex, h] at this
  · rintro rfl
    by_cases ht : t = t'
    · rw [ht]
    · obtain ⟨a, ha, -⟩ := exists_ne_ne_fin_four j j
      refine Quot.sound ⟨a, Pi.single_eq_of_ne ha.symm _, ?_, fun c => rfl⟩
      change t.rev = t'
      fin_cases t <;> fin_cases t' <;> first | rfl | exact absurd rfl ht

/-- On the double, local edges are identified exactly when they carry the same vertex labels. -/
theorem doubleGluing_eqvGen_iff (e e' : Fin 2 × Fin 4 × Fin 4) :
    Relation.EqvGen doubleGluing.EdgeRel e e' ↔ e'.2 = e.2 := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => obtain ⟨_, _, _, _, h⟩ := hxy; exact h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih2.trans ih1
  · obtain ⟨t, j, k⟩ := e
    obtain ⟨t', j', k'⟩ := e'
    rintro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    by_cases ht : t' = t
    · subst ht; exact .refl _
    · obtain ⟨a, hj, hk⟩ : ∃ a : Fin 4, j' ≠ a ∧ k' ≠ a :=
        exists_ne_ne_fin_four j' k'
      refine .rel _ _ ⟨a, hj, hk, ?_, rfl⟩
      change t.rev = t'
      fin_cases t <;> fin_cases t' <;> first | rfl | exact absurd rfl ht

/-- The unknot in the double: the edge cycle `01, 12, 23, 03` (as local edges of both copies). -/
def unknotEdges : Set (Fin 2 × Fin 4 × Fin 4) :=
  {e | e.2 = (0, 1) ∨ e.2 = (1, 2) ∨ e.2 = (2, 3) ∨ e.2 = (0, 3)}

/-- The realisation of `unknotEdges` in the double of `Δ³`. -/
def unknot : Set doubleGluing.space :=
  {p | ∃ e ∈ unknotEdges, ∃ x : stdSimplex ℝ (Fin 4), (∀ a, a ≠ e.2.1 → a ≠ e.2.2 →
    (x : Fin 4 → ℝ) a = 0) ∧ Quot.mk _ ⟨e.1, x⟩ = p}

/-- The unknot is non-empty. -/
theorem unknot_nonempty : unknot.Nonempty :=
  ⟨_, (0, 0, 1), Or.inl rfl, ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩,
    fun _ h _ => Pi.single_eq_of_ne h _, rfl⟩

/-- The unknot edges through each vertex: two edge classes, as labelled pairs. -/
theorem unknot_two : ∀ j : Fin 4, ∃ p₁ p₂ : Fin 4 × Fin 4,
    (p₁ = (0, 1) ∨ p₁ = (1, 2) ∨ p₁ = (2, 3) ∨ p₁ = (0, 3)) ∧
    (p₂ = (0, 1) ∨ p₂ = (1, 2) ∨ p₂ = (2, 3) ∨ p₂ = (0, 3)) ∧ p₁.1 < p₁.2 ∧ p₂.1 < p₂.2 ∧
    p₂ ≠ p₁ ∧ ∀ a b : Fin 4, ((a, b) = (0, 1) ∨ (a, b) = (1, 2) ∨ (a, b) = (2, 3) ∨
      (a, b) = (0, 3)) → a < b → ((a = j ∨ b = j) ↔ (p₁ = (a, b) ∨ p₂ = (a, b))) := by
  intro j
  fin_cases j
  · exact ⟨(0, 1), (0, 3), by decide⟩
  · exact ⟨(0, 1), (1, 2), by decide⟩
  · exact ⟨(1, 2), (2, 3), by decide⟩
  · exact ⟨(2, 3), (0, 3), by decide⟩

/-- Along a closed curve that does not back-track in the double of `Δ³` the charge of
`DTetrahedron.standard`, `1` on the edges `02`, `13` and `0` on the others, has an even sum: the
curve crosses the two copies in turn, and it changes from the faces `0`, `2` to the faces `1`, `3`
and back. -/
theorem even_sum_standard_charge (m : ℕ) [NeZero m] (t : Fin m → Fin 2) (enter leave : Fin m → Fin 4)
    (h : ∀ i, enter i ≠ leave i ∧
      doubleGluing.partner (t i, leave i) = (t (i + 1), enter (i + 1))) :
    Even (∑ i, DTetrahedron.standard.charge.toFun (enter i) (leave i)) := by
  let σ : Fin 2 → ℤˣ := ![1, -1]
  let ε : Fin 4 → ℤˣ := ![1, -1, 1, -1]
  have key : ∀ a b : Fin 4, a ≠ b → ∀ s : Fin 2,
      (-1 : ℤˣ) ^ DTetrahedron.standard.charge.toFun a b = σ s * σ s.rev * (ε a * ε b) := by
    intro a b hab s
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | (fin_cases s <;> rfl)
  have ht : ∀ i, t (i + 1) = (t i).rev := fun i => (congrArg Prod.fst (h i).2).symm
  have he : ∀ i, enter (i + 1) = leave i := fun i => (congrArg Prod.snd (h i).2).symm
  have hp : ∏ i, (-1 : ℤˣ) ^ DTetrahedron.standard.charge.toFun (enter i) (leave i) = 1 := by
    have h1 : ∀ f : Fin m → ℤˣ, ∏ i, f i * f (i + 1) = 1 := fun f => by
      rw [Finset.prod_mul_distrib, Fintype.prod_equiv (Equiv.addRight (1 : Fin m))
        (fun i => f (i + 1)) f fun _ => rfl, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => Int.units_mul_self _
    calc ∏ i, (-1 : ℤˣ) ^ DTetrahedron.standard.charge.toFun (enter i) (leave i)
        = ∏ i, σ (t i) * σ (t (i + 1)) * (ε (enter i) * ε (enter (i + 1))) :=
          Finset.prod_congr rfl fun i _ => by rw [key _ _ (h i).1 (t i), ht, he]
      _ = 1 := by
          rw [Finset.prod_mul_distrib, h1 fun i => σ (t i), h1 fun i => ε (enter i), mul_one]
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  have h2 : (-1 : ℤˣ) ^ (∑ i, DTetrahedron.standard.charge.toFun (enter i) (leave i)) = 1 :=
    (map_sum (zmultiplesHom (Additive ℤˣ) (Additive.ofMul (-1))) _ _).trans hp
  rw [hodd.neg_one_zpow] at h2
  exact absurd h2 (by decide)

/-- The D-triangulation of the unknot in `S³` by the double of `Δ³`: the two copies carry the
D-tetrahedron `DTetrahedron.standard` with opposite signs, every edge has two local edges, the
unknot edges `01, 12, 23, 03` carry total charge `0 + 0` and the edges `02, 13` carry `1 + 1`.
The double of `Δ³` is `S³`; that it has no cone-singular point is a hypothesis here, discharged by
`DTriangulation.DoubleSphere.not_isConeSingularPoint_double` in `DTriangulation.sphereUnknotS3`. -/
def sphereUnknot (hW : ∀ p : doubleGluing.space, ¬IsConeSingularPoint p) :
    DTriangulation doubleGluing.space unknot where
  n := 2
  gluing := doubleGluing
  homeo := Homeomorph.refl _
  isManifold := hW
  nonempty := unknot_nonempty
  isOrdered _ _ _ _ _ h := h
  vertex_ne := doubleGluing_vertex_ne
  sign t := if t = 0 then 1 else -1
  sign_partner f := by
    obtain ⟨t, a⟩ := f
    fin_cases t <;> simp [doubleGluing]
  tet _ := DTetrahedron.standard
  cocycle_partner _ _ _ _ _ := rfl
  H := unknotEdges
  H_lt e he := by rcases he with h | h | h | h <;> rw [h] <;> decide
  H_saturated e e' h he := by
    rw [doubleGluing_eqvGen_iff] at h
    simpa only [unknotEdges, Set.mem_ofPred_eq, h] using he
  H_two t j := by
    obtain ⟨p₁, p₂, hp₁, hp₂, h₁, h₂, hne, hall⟩ := unknot_two j
    refine ⟨(t, p₁), hp₁, (t, p₂), hp₂, h₁, h₂, fun h => hne ?_, ?_⟩
    · exact (doubleGluing_eqvGen_iff _ _).1 h
    · rintro ⟨t', a, b⟩ he hab
      simp only [doubleGluing_vertex_eq_iff, doubleGluing_eqvGen_iff]
      exact hall a b he hab
  L_eq := rfl
  charge_edge e he := by
    obtain ⟨t, j, k⟩ := e
    rw [Finset.sum_filter]
    simp only [doubleGluing_eqvGen_iff, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four]
    fin_cases j <;> fin_cases k <;>
      simp_all [unknotEdges, DTetrahedron.standard, IntegralCharge.diag02]
  charge_even m _ := even_sum_standard_charge m

variable (hW : ∀ p : doubleGluing.space, ¬IsConeSingularPoint p)

/-- A D-triangulation has a non-empty link, hence at least one tetrahedron. -/
theorem n_ne_zero {W : Type*} [TopologicalSpace W] {L : Set W} (D : DTriangulation W L) :
    D.n ≠ 0 := by
  obtain ⟨p, hp⟩ := D.nonempty
  rw [D.L_eq] at hp
  obtain ⟨e, -, -⟩ := hp
  have := e.1.2
  omega

/-- There is no D-triangulation of an empty link. -/
theorem not_nonempty_empty_link {W : Type*} [TopologicalSpace W] :
    ¬Nonempty (DTriangulation W (∅ : Set W)) :=
  fun ⟨D⟩ => D.nonempty.ne_empty rfl

/-- The double of a D-tetrahedron with opposite signs has D-scissors congruence class `0`. -/
theorem sphereUnknot_dClass : (sphereUnknot hW).dClass = 0 := by
  change (QuotientAddGroup.mk (∑ t : Fin 2, ((if t = 0 then 1 else -1 : ℤˣ) : ℤ) •
    Finsupp.single DTetrahedron.standard 1) : DecoratedBlochGroup) = 0
  rw [Fin.sum_univ_two]
  simp

/-- Relabelling the tetrahedra (a bijection preserving tetrahedra and signs) does not change
`c_D`. -/
theorem dClass_eq_of_equiv {W : Type*} [TopologicalSpace W] {L : Set W}
    (D D' : DTriangulation W L) (e : Fin D.n ≃ Fin D'.n) (htet : ∀ t, D'.tet (e t) = D.tet t)
    (hsign : ∀ t, D'.sign (e t) = D.sign t) : D'.dClass = D.dClass := by
  unfold dClass
  congr 1
  exact (Fintype.sum_equiv e _ _ fun t => by rw [htet, hsign]).symm

/-- The double of `DTetrahedron.standard` carries the trivial flat `B`-bundle: its cocycle is the
coboundary of `g = [[1, ∑ⱼ xⱼ hⱼ], [0, 1]]` in the barycentric coordinates `x` of the double. -/
theorem sphereUnknot_isTrivialBundle : (sphereUnknot hW).IsTrivialBundle := by
  refine ⟨fun p => DTetrahedron.unipotent (∑ i, ((doubleCoords p i : ℝ) : ℂ) *
    DTetrahedron.standardHeight i), fun p => by simp [DTetrahedron.unipotent], fun t j k => ?_⟩
  have hv (j : Fin 4) : ∑ i, ((doubleCoords (doubleGluing.vertex t j) i : ℝ) : ℂ) *
      DTetrahedron.standardHeight i = DTetrahedron.standardHeight j := by
    simp [doubleCoords, TetrahedralGluing.vertex, Pi.single_apply, apply_ite (fun r : ℝ => (r : ℂ)),
      ite_mul]
  change DTetrahedron.unipotent _ = DTetrahedron.unipotent (∑ i, ((doubleCoords
    (doubleGluing.vertex t j) i : ℝ) : ℂ) * _) * (DTetrahedron.unipotent (∑ i, ((doubleCoords
    (doubleGluing.vertex t k) i : ℝ) : ℂ) * _))⁻¹
  rw [hv, hv]
  exact eq_mul_inv_of_mul_eq (by rw [DTetrahedron.unipotent_mul, sub_add_cancel])

/-- Non-instance criterion: two local edges with the same ends in `W` and different cocycle values
rule out a trivial bundle (a coboundary takes one value per pair of ends). -/
theorem not_isTrivialBundle_of_ne {W : Type*} [TopologicalSpace W] {L : Set W}
    (D : DTriangulation W L) (t t' : Fin D.n) (j k j' k' : Fin 4)
    (hj : D.gluing.vertex t j = D.gluing.vertex t' j')
    (hk : D.gluing.vertex t k = D.gluing.vertex t' k')
    (hne : (D.tet t).cocycle j k ≠ (D.tet t').cocycle j' k') : ¬D.IsTrivialBundle := by
  rintro ⟨g, -, hg⟩
  exact hne (by rw [hg, hg, hj, hk])

end DTriangulation

namespace DTriangulation.DoubleSphere

open Metric

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S2" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "S3" => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The radial map `(x, t) ↦ t • x` from `S² × [0, 1]` to the closed unit ball. -/
def radialAux (z : S2 × unitInterval) : closedBall (0 : E3) 1 :=
  ⟨(z.2 : ℝ) • (z.1 : E3), by
    rw [mem_closedBall, dist_zero_right, norm_smul, norm_eq_of_mem_sphere z.1, mul_one,
      Real.norm_of_nonneg (unitInterval.nonneg _)]
    exact unitInterval.le_one _⟩

/-- The radial map `[x, t] ↦ t • x` from the closed cone on `S²` to the closed unit ball. -/
def radial : ClosedCone S2 → closedBall (0 : E3) 1 :=
  Quot.lift radialAux fun a b h => Subtype.ext (by simp [radialAux, h.1, h.2])

theorem continuous_radial : Continuous radial :=
  continuous_quot_lift _ (Continuous.subtype_mk (by fun_prop) _)

theorem radial_injective : Function.Injective radial := by
  intro a b hab
  obtain ⟨⟨x, s⟩, rfl⟩ := Quot.exists_rep a
  obtain ⟨⟨y, t⟩, rfl⟩ := Quot.exists_rep b
  have h' : (s : ℝ) • (x : E3) = (t : ℝ) • (y : E3) := congrArg Subtype.val hab
  have hn := congrArg norm h'
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
    Real.norm_of_nonneg (unitInterval.nonneg s), Real.norm_of_nonneg (unitInterval.nonneg t),
    mul_one, mul_one] at hn
  obtain rfl : s = t := Subtype.ext hn
  by_cases hs : (s : ℝ) = 0
  · exact Quot.sound ⟨Subtype.ext hs, Subtype.ext hs⟩
  · obtain rfl : x = y := Subtype.ext (smul_right_injective E3 hs h')
    rfl

theorem radial_surjective : Function.Surjective radial := by
  rintro ⟨z, hz⟩
  rw [mem_closedBall, dist_zero_right] at hz
  by_cases h0 : z = 0
  · refine ⟨Quot.mk _ (⟨EuclideanSpace.single 0 1, by simp⟩, 0), Subtype.ext ?_⟩
    change ((0 : unitInterval) : ℝ) • _ = z
    simp [h0]
  · refine ⟨Quot.mk _ (⟨‖z‖⁻¹ • z, ?_⟩, ⟨‖z‖, norm_nonneg _, hz⟩), Subtype.ext ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    · change ‖z‖ • (‖z‖⁻¹ • z) = z
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]

/-- The cone on `S²` is the closed unit ball of `ℝ³`. -/
def coneHomeomorph : ClosedCone S2 ≃ₜ closedBall (0 : E3) 1 :=
  continuous_radial.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨radial_injective, radial_surjective⟩)

theorem coneHomeomorph_symm_zero (x : S2) :
    coneHomeomorph.symm ⟨0, mem_closedBall_self zero_le_one⟩ = Quot.mk _ (x, 0) := by
  rw [Homeomorph.symm_apply_eq]
  apply Subtype.ext
  change (0 : E3) = ((0 : unitInterval) : ℝ) • (x : E3)
  simp

/-- Cone neighbourhoods pull back along homeomorphisms. -/
theorem isConeNeighborhood_preimage {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Type*} [TopologicalSpace X] (e : M ≃ₜ N) {p : M} {U : Set N}
    (h : IsConeNeighborhood (e p) U X) : IsConeNeighborhood p (e ⁻¹' U) X := by
  obtain ⟨hU, f, x, hx⟩ := h
  refine ⟨e.continuous.continuousAt.preimage_mem_nhds hU,
    (e.subtype (q := (· ∈ U)) fun _ => Iff.rfl).trans f, x, ?_⟩
  exact hx

/-- The north pole `e₃` of `S³`. -/
def north : S3 := ⟨EuclideanSpace.single 3 1, by simp⟩

/-- The closed northern hemisphere. -/
def hemi : Set S3 := {z | 0 ≤ (z : E4) 3}

theorem sq_three_add (z : E4) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  simp

theorem sq_norm_three (y : E3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp

/-- The first three coordinates. -/
def proj3 (z : E4) : E3 := !₂[z 0, z 1, z 2]

theorem continuous_proj3 : Continuous proj3 := by
  unfold proj3
  fun_prop

theorem proj3_apply (z : E4) (i : Fin 3) : proj3 z i = z (Fin.castSucc i) := by
  fin_cases i <;> rfl

theorem norm_proj3_sq (z : E4) : ‖proj3 z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  rw [sq_norm_three]; rfl

/-- The hemisphere projects onto the closed unit ball of `ℝ³`. -/
def hemiProj (z : hemi) : closedBall (0 : E3) 1 :=
  ⟨proj3 z.1, by
    rw [mem_closedBall, dist_zero_right]
    have h1 := sq_three_add (z.1 : E4)
    rw [mem_sphere_zero_iff_norm.1 z.1.2] at h1
    have h2 := norm_proj3_sq (z.1 : E4)
    nlinarith [norm_nonneg (proj3 (z.1 : E4)), sq_nonneg ((z.1 : E4) 3)]⟩

theorem continuous_hemiProj : Continuous hemiProj :=
  Continuous.subtype_mk (continuous_proj3.comp (continuous_subtype_val.comp
    continuous_subtype_val)) _

theorem hemiProj_injective : Function.Injective hemiProj := by
  rintro ⟨⟨z, hz⟩, hz3⟩ ⟨⟨w, hw⟩, hw3⟩ h
  have h' : proj3 z = proj3 w := congrArg Subtype.val h
  have e0 : z 0 = w 0 := congrFun (congrArg (fun v : E3 => (v : Fin 3 → ℝ)) h') 0
  have e1 : z 1 = w 1 := congrFun (congrArg (fun v : E3 => (v : Fin 3 → ℝ)) h') 1
  have e2 : z 2 = w 2 := congrFun (congrArg (fun v : E3 => (v : Fin 3 → ℝ)) h') 2
  have nz := sq_three_add z
  have nw := sq_three_add w
  rw [norm_eq_of_mem_sphere ⟨z, hz⟩] at nz
  rw [norm_eq_of_mem_sphere ⟨w, hw⟩] at nw
  change 0 ≤ z 3 at hz3
  change 0 ≤ w 3 at hw3
  have e3 : z 3 = w 3 := by
    have : z 3 ^ 2 = w 3 ^ 2 := by rw [e0, e1, e2] at nz; linarith
    exact (pow_left_inj₀ hz3 hw3 two_ne_zero).1 this
  apply Subtype.ext; apply Subtype.ext
  ext i
  fin_cases i
  exacts [e0, e1, e2, e3]

/-- The point of the northern hemisphere above `y`. -/
def lift4 (y : E3) (s : ℝ) : E4 := !₂[y 0, y 1, y 2, s]

theorem norm_lift4_sq (y : E3) (s : ℝ) : ‖lift4 y s‖ ^ 2 = ‖y‖ ^ 2 + s ^ 2 := by
  rw [sq_three_add, sq_norm_three]; rfl

theorem lift4_mem_sphere {y : E3} (hy : ‖y‖ ≤ 1) :
    lift4 y (Real.sqrt (1 - ‖y‖ ^ 2)) ∈ S3 := by
  rw [mem_sphere_zero_iff_norm]
  have h := norm_lift4_sq y (Real.sqrt (1 - ‖y‖ ^ 2))
  rw [Real.sq_sqrt (by nlinarith [norm_nonneg y])] at h
  nlinarith [norm_nonneg (lift4 y (Real.sqrt (1 - ‖y‖ ^ 2)))]

theorem hemiProj_surjective : Function.Surjective hemiProj := by
  rintro ⟨y, hy⟩
  rw [mem_closedBall, dist_zero_right] at hy
  refine ⟨⟨⟨_, lift4_mem_sphere hy⟩, Real.sqrt_nonneg _⟩, Subtype.ext ?_⟩
  ext i
  fin_cases i <;> rfl

local instance : CompactSpace hemi :=
  isCompact_iff_compactSpace.1 (isClosed_le continuous_const
    ((continuous_apply 3).comp ((PiLp.continuous_ofLp 2 _).comp
      continuous_subtype_val))).isCompact

/-- The closed northern hemisphere of `S³` is homeomorphic to the closed unit ball of `ℝ³`. -/
def hemiHomeomorph : hemi ≃ₜ closedBall (0 : E3) 1 :=
  continuous_hemiProj.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨hemiProj_injective, hemiProj_surjective⟩)

theorem hemi_mem_nhds : hemi ∈ 𝓝 north := by
  have hc : Continuous fun z : S3 => (z : E4) 3 :=
    (continuous_apply 3).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  refine Filter.mem_of_superset (hc.isOpen_preimage _ isOpen_Ioi |>.mem_nhds ?_)
    fun z hz => show (0 : ℝ) ≤ _ from le_of_lt hz
  simp [north]

theorem isConeNeighborhood_north : IsConeNeighborhood north hemi S2 := by
  refine ⟨hemi_mem_nhds, hemiHomeomorph.trans coneHomeomorph.symm,
    ⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
  rw [Homeomorph.trans_apply, ← coneHomeomorph_symm_zero]
  congr 1
  apply Subtype.ext
  change proj3 (EuclideanSpace.single 3 1) = 0
  ext i
  fin_cases i <;> simp [proj3]

/-- A reflection of `ℝ⁴` moving `q` to the north pole, as a self-homeomorphism of `S³`. -/
def toNorth (q : S3) : S3 ≃ₜ S3 :=
  (Submodule.reflection (ℝ ∙ ((q : E4) - north))ᗮ).toHomeomorph.subtype fun z => by
    simp

theorem toNorth_apply_self (q : S3) : toNorth q q = north := by
  apply Subtype.ext
  exact Submodule.reflection_sub (by rw [norm_eq_of_mem_sphere q, norm_eq_of_mem_sphere north])

theorem exists_isConeNeighborhood_sphere (q : S3) : ∃ U : Set S3, IsConeNeighborhood q U S2 :=
  ⟨_, isConeNeighborhood_preimage (toNorth q) (by rw [toNorth_apply_self]; exact
    isConeNeighborhood_north)⟩

/-- Barycentric coordinates of `y ∈ ℝ³` for the simplex `0, e₀, e₁, e₂`. -/
def bary (y : E3) : Fin 4 → ℝ := ![1 - y 0 - y 1 - y 2, y 0, y 1, y 2]

theorem continuous_bary_apply (a : Fin 4) : Continuous fun y : E3 => bary y a := by
  fin_cases a <;> simp only [bary] <;> fun_prop

/-- The solid simplex in `ℝ³`. -/
def simplex3 : Set E3 := {y | ∀ a, 0 ≤ bary y a}

theorem isClosed_simplex3 : IsClosed simplex3 := by
  simp only [simplex3, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_bary_apply a)

theorem isOpen_simplex3_pos : IsOpen {y : E3 | ∀ a, 0 < bary y a} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (continuous_bary_apply a)

theorem convex_simplex3 : Convex ℝ simplex3 := by
  intro x hx y hy s t hs ht hst a
  have hx' := hx a
  have hy' := hy a
  fin_cases a <;> simp_all [bary] <;> nlinarith

theorem simplex3_subset_closedBall : simplex3 ⊆ closedBall 0 1 := by
  intro y hy
  have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3
  simp only [bary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
  rw [mem_closedBall, dist_zero_right]
  have := sq_norm_three y
  nlinarith [norm_nonneg y]

theorem exists_pos_add_smul_mem {y : E3} (hy : y ∈ interior simplex3) (v : E3) :
    ∃ δ : ℝ, 0 < δ ∧ y + δ • v ∈ simplex3 := by
  have hc : Filter.Tendsto (fun δ : ℝ => y + δ • v) (𝓝 0) (𝓝 y) := by
    have : Continuous fun δ : ℝ => y + δ • v := by fun_prop
    simpa using this.tendsto 0
  have h := ((hc.eventually (mem_interior_iff_mem_nhds.1 hy)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
  obtain ⟨δ, hδ, hpos⟩ := h.exists
  exact ⟨δ, hpos, hδ⟩

theorem interior_simplex3 : interior simplex3 = {y | ∀ a, 0 < bary y a} := by
  apply subset_antisymm
  · intro y hy a
    refine lt_of_le_of_ne (interior_subset hy a) fun h => ?_
    fin_cases a
    · obtain ⟨δ, hδ, hm⟩ := exists_pos_add_smul_mem hy !₂[1, 1, 1]
      have := hm 0
      simp [bary] at h this
      linarith
    · obtain ⟨δ, hδ, hm⟩ := exists_pos_add_smul_mem hy !₂[-1, 0, 0]
      have := hm 1
      simp [bary] at h this
      linarith
    · obtain ⟨δ, hδ, hm⟩ := exists_pos_add_smul_mem hy !₂[0, -1, 0]
      have := hm 2
      simp [bary] at h this
      linarith
    · obtain ⟨δ, hδ, hm⟩ := exists_pos_add_smul_mem hy !₂[0, 0, -1]
      have := hm 3
      simp [bary] at h this
      linarith
  · exact interior_maximal (fun y hy a => (hy a).le) isOpen_simplex3_pos

theorem frontier_simplex3 :
    frontier simplex3 = {y | y ∈ simplex3 ∧ ∃ a, bary y a = 0} := by
  rw [frontier, isClosed_simplex3.closure_eq, interior_simplex3]
  ext y
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_forall, not_lt]
  constructor
  · rintro ⟨hy, a, ha⟩
    exact ⟨hy, a, le_antisymm ha (hy a)⟩
  · rintro ⟨hy, a, ha⟩
    exact ⟨hy, a, ha.le⟩

theorem interior_simplex3_nonempty : (interior simplex3).Nonempty := by
  refine ⟨!₂[1 / 4, 1 / 4, 1 / 4], ?_⟩
  rw [interior_simplex3]
  intro a
  fin_cases a <;> norm_num [bary, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- A homeomorphism of `ℝ³` taking the solid simplex to the closed unit ball and its boundary to
the unit sphere. -/
theorem exists_ballHomeo : ∃ h : E3 ≃ₜ E3, h '' interior simplex3 = ball 0 1 ∧
    h '' closure simplex3 = closedBall 0 1 ∧ h '' frontier simplex3 = sphere 0 1 :=
  exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex_simplex3
    interior_simplex3_nonempty (isBounded_closedBall.subset simplex3_subset_closedBall)

/-- A chosen homeomorphism of `ℝ³` carrying the solid simplex onto the closed unit ball. -/
def ballHomeo : E3 ≃ₜ E3 := Classical.choose exists_ballHomeo

theorem ballHomeo_mem_closedBall {y : E3} (hy : y ∈ simplex3) : ‖ballHomeo y‖ ≤ 1 := by
  have h : ballHomeo '' closure simplex3 = closedBall 0 1 :=
    (Classical.choose_spec exists_ballHomeo).2.1
  rw [isClosed_simplex3.closure_eq] at h
  have : ballHomeo y ∈ closedBall (0 : E3) 1 := h ▸ Set.mem_image_of_mem _ hy
  simpa using this

theorem norm_ballHomeo_eq_one {y : E3} (hy : y ∈ simplex3) :
    ‖ballHomeo y‖ = 1 ↔ ∃ a, bary y a = 0 := by
  have h : ballHomeo '' frontier simplex3 = sphere 0 1 :=
    (Classical.choose_spec exists_ballHomeo).2.2
  rw [frontier_simplex3] at h
  constructor
  · intro h1
    have : ballHomeo y ∈ sphere (0 : E3) 1 := by simpa using h1
    rw [← h] at this
    obtain ⟨z, ⟨-, hz⟩, hzy⟩ := this
    rw [ballHomeo.injective hzy] at hz
    exact hz
  · intro ha
    have : ballHomeo y ∈ sphere (0 : E3) 1 := h ▸ Set.mem_image_of_mem _ ⟨hy, ha⟩
    simpa using this

/-- A point of `Δ³` as a point of the solid simplex in `ℝ³` (drop the coordinate `0`). -/
def drop0 (f : Fin 4 → ℝ) : E3 := !₂[f 1, f 2, f 3]

/-- A point of `Δ³` as a point of the solid simplex in `ℝ³` (drop the coordinate `0`). -/
def toR3 (x : stdSimplex ℝ (Fin 4)) : E3 := drop0 x.1

theorem continuous_toR3 : Continuous toR3 := by
  have : Continuous drop0 := by unfold drop0; fun_prop
  exact this.comp continuous_subtype_val

theorem bary_toR3 (x : stdSimplex ℝ (Fin 4)) : bary (toR3 x) = x.1 := by
  have hs := x.2.2
  rw [Fin.sum_univ_four] at hs
  funext a
  fin_cases a <;> simp [bary, toR3, drop0]
  linarith

theorem toR3_mem (x : stdSimplex ℝ (Fin 4)) : toR3 x ∈ simplex3 := fun a => by
  rw [bary_toR3]; exact x.2.1 a

theorem exists_toR3_eq {y : E3} (hy : y ∈ simplex3) : ∃ x, toR3 x = y := by
  refine ⟨⟨bary y, hy, ?_⟩, ?_⟩
  · simp [bary, Fin.sum_univ_four]; ring
  · ext i
    fin_cases i <;> rfl

theorem lift4_inj {y y' : E3} {s s' : ℝ} (h : lift4 y s = lift4 y' s') : y = y' ∧ s = s' := by
  have hc := fun i => congrFun (congrArg (fun v : E4 => (v : Fin 4 → ℝ)) h) i
  refine ⟨?_, by simpa [lift4] using hc 3⟩
  ext i
  fin_cases i
  · simpa [lift4] using hc 0
  · simpa [lift4] using hc 1
  · simpa [lift4] using hc 2

/-- The sign of the copy `t` of `Δ³`: the upper (`t = 0`) or lower hemisphere. -/
def sgn (t : Fin 2) : ℝ := if t = 0 then 1 else -1

theorem sgn_sq (t : Fin 2) : sgn t ^ 2 = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- The point of `S³` for the point `x` of the copy `t` of `Δ³`. -/
def doubleMapAux (p : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) : E4 :=
  lift4 (ballHomeo (toR3 p.2)) (sgn p.1 * Real.sqrt (1 - ‖ballHomeo (toR3 p.2)‖ ^ 2))

theorem doubleMapAux_mem (p : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) : doubleMapAux p ∈ S3 := by
  have hb := ballHomeo_mem_closedBall (toR3_mem p.2)
  rw [mem_sphere_zero_iff_norm]
  change ‖lift4 _ _‖ = 1
  have h := norm_lift4_sq (ballHomeo (toR3 p.2))
    (sgn p.1 * Real.sqrt (1 - ‖ballHomeo (toR3 p.2)‖ ^ 2))
  rw [mul_pow, sgn_sq, one_mul, Real.sq_sqrt (by nlinarith [norm_nonneg (ballHomeo (toR3 p.2))])]
    at h
  nlinarith [norm_nonneg (lift4 (ballHomeo (toR3 p.2))
    (sgn p.1 * Real.sqrt (1 - ‖ballHomeo (toR3 p.2)‖ ^ 2)))]

theorem sqrt_eq_zero_iff_face (x : stdSimplex ℝ (Fin 4)) :
    Real.sqrt (1 - ‖ballHomeo (toR3 x)‖ ^ 2) = 0 ↔ ∃ a, x.1 a = 0 := by
  have hb := ballHomeo_mem_closedBall (toR3_mem x)
  rw [← bary_toR3 x, ← norm_ballHomeo_eq_one (toR3_mem x), Real.sqrt_eq_zero']
  constructor
  · intro h
    nlinarith [norm_nonneg (ballHomeo (toR3 x))]
  · intro h; rw [h]; norm_num

/-- The double of `Δ³` maps to `S³`. -/
def doubleMap : doubleGluing.space → S3 :=
  Quot.lift (fun p => ⟨doubleMapAux p, doubleMapAux_mem p⟩) fun p q ⟨a, ha, _, hc⟩ => by
    have hx : q.2 = p.2 := Subtype.ext (funext fun c => hc c)
    have h0 := (sqrt_eq_zero_iff_face p.2).2 ⟨a, ha⟩
    apply Subtype.ext
    simp only [doubleMapAux, hx, h0, mul_zero]

theorem continuous_doubleMap : Continuous doubleMap := by
  refine continuous_quot_lift _ (Continuous.subtype_mk (continuous_sigma fun t => ?_) _)
  have h1 : Continuous fun x : stdSimplex ℝ (Fin 4) => ballHomeo (toR3 x) :=
    ballHomeo.continuous.comp continuous_toR3
  unfold doubleMapAux lift4
  fun_prop

theorem doubleMap_injective : Function.Injective doubleMap := by
  rintro ⟨t, x⟩ ⟨t', x'⟩ h
  obtain ⟨h1, h2⟩ := lift4_inj (congrArg Subtype.val h)
  obtain rfl : x = x' := by
    have := congrArg bary (ballHomeo.injective h1)
    rw [bary_toR3, bary_toR3] at this
    exact Subtype.ext this
  by_cases ht : t = t'
  · subst ht; rfl
  · have hr : Real.sqrt (1 - ‖ballHomeo (toR3 x)‖ ^ 2) = 0 := by
      have hs : sgn t = -sgn t' := by
        unfold sgn
        fin_cases t <;> fin_cases t' <;> simp_all
      simp only [hs] at h2
      have : sgn t' ≠ 0 := by unfold sgn; split_ifs <;> norm_num
      have hr2 : sgn t' * Real.sqrt (1 - ‖ballHomeo (toR3 x)‖ ^ 2) = 0 := by linarith
      exact (mul_eq_zero.1 hr2).resolve_left this
    obtain ⟨a, ha⟩ := (sqrt_eq_zero_iff_face x).1 hr
    refine Quot.sound ⟨a, ha, ?_, fun c => rfl⟩
    change t.rev = t'
    fin_cases t <;> fin_cases t' <;> first | rfl | exact absurd rfl ht

theorem doubleMap_surjective : Function.Surjective doubleMap := by
  rintro ⟨z, hz⟩
  have hn := sq_three_add z
  rw [mem_sphere_zero_iff_norm.1 hz] at hn
  have hy : proj3 z ∈ closedBall (0 : E3) 1 := by
    rw [mem_closedBall, dist_zero_right]
    have := norm_proj3_sq z
    nlinarith [norm_nonneg (proj3 z), sq_nonneg (z 3)]
  have himg : ballHomeo '' closure simplex3 = closedBall 0 1 :=
    (Classical.choose_spec exists_ballHomeo).2.1
  rw [isClosed_simplex3.closure_eq] at himg
  rw [← himg] at hy
  obtain ⟨k, hk, hky⟩ := hy
  obtain ⟨x, rfl⟩ := exists_toR3_eq hk
  have hs : 1 - ‖ballHomeo (toR3 x)‖ ^ 2 = z 3 ^ 2 := by
    rw [hky, norm_proj3_sq]; linarith
  refine ⟨Quot.mk _ ⟨if 0 ≤ z 3 then 0 else 1, x⟩, Subtype.ext ?_⟩
  change lift4 _ _ = z
  rw [hs, Real.sqrt_sq_eq_abs, hky]
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change sgn (if 0 ≤ z 3 then 0 else 1) * |z 3| = z 3
    unfold sgn
    split_ifs with h1 h2 h2
    · rw [abs_of_nonneg h1, one_mul]
    · simp at h2
    · simp at h2
    · rw [abs_of_neg (not_le.1 h1)]; ring

local instance : CompactSpace (stdSimplex ℝ (Fin 4)) :=
  isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))

/-- The double of `Δ³` is the 3-sphere. -/
def doubleHomeomorph : doubleGluing.space ≃ₜ S3 :=
  continuous_doubleMap.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨doubleMap_injective, doubleMap_surjective⟩)

/-- No point of the double of `Δ³` is cone-singular: the double is `S³`. -/
theorem not_isConeSingularPoint_double (p : doubleGluing.space) :
    ¬IsConeSingularPoint p := fun h => by
  obtain ⟨U, hU⟩ := exists_isConeNeighborhood_sphere (doubleHomeomorph p)
  exact h ⟨_, isConeNeighborhood_preimage doubleHomeomorph hU⟩

end DTriangulation.DoubleSphere

/-- The unknot in `S³`, D-triangulated by the double of `Δ³` (`DTriangulation.sphereUnknot`), its
manifold hypothesis discharged by `DTriangulation.DoubleSphere.not_isConeSingularPoint_double`
(the double of `Δ³` is homeomorphic to `S³`). Two D-tetrahedra `DTetrahedron.standard` with
opposite signs, the trivial flat `B`-bundle, the unknot on the edge cycle `01, 12, 23, 03`. -/
def DTriangulation.sphereUnknotS3 : DTriangulation DTriangulation.doubleGluing.space
    DTriangulation.unknot :=
  DTriangulation.sphereUnknot DTriangulation.DoubleSphere.not_isConeSingularPoint_double

namespace DTriangulation

/-- The unknot in `S³` (the double of `Δ³`) has a D-triangulation, unconditionally: the structure
is built here in full, not through `DTriangulation.sphereUnknot`, with the manifold condition
discharged by `DTriangulation.DoubleSphere.not_isConeSingularPoint_double`. Its charge law is the
source's: total `0 + 0` on the unknot edges `01, 12, 23, 03`, `1 + 1` on the edges `02, 13`. -/
theorem nonempty_dTriangulation_unknotS3 : Nonempty (DTriangulation doubleGluing.space unknot) :=
  ⟨{ n := 2
     gluing := doubleGluing
     homeo := Homeomorph.refl _
     isManifold := DoubleSphere.not_isConeSingularPoint_double
     nonempty := unknot_nonempty
     isOrdered := fun _ _ _ _ _ h => h
     vertex_ne := doubleGluing_vertex_ne
     sign := fun t => if t = 0 then 1 else -1
     sign_partner := fun f => by
       obtain ⟨t, a⟩ := f
       fin_cases t <;> simp [doubleGluing]
     tet := fun _ => DTetrahedron.standard
     cocycle_partner := fun _ _ _ _ _ => rfl
     H := unknotEdges
     H_lt := fun e he => by rcases he with h | h | h | h <;> rw [h] <;> decide
     H_saturated := fun e e' h he => by
       rw [doubleGluing_eqvGen_iff] at h
       simpa only [unknotEdges, Set.mem_ofPred_eq, h] using he
     H_two := fun t j => by
       obtain ⟨p₁, p₂, hp₁, hp₂, h₁, h₂, hne, hall⟩ := unknot_two j
       refine ⟨(t, p₁), hp₁, (t, p₂), hp₂, h₁, h₂, fun h => hne ?_, ?_⟩
       · exact (doubleGluing_eqvGen_iff _ _).1 h
       · rintro ⟨t', a, b⟩ he hab
         simp only [doubleGluing_vertex_eq_iff, doubleGluing_eqvGen_iff]
         exact hall a b he hab
     L_eq := rfl
     charge_edge := fun e he => by
       obtain ⟨t, j, k⟩ := e
       rw [Finset.sum_filter]
       simp only [doubleGluing_eqvGen_iff, Fintype.sum_prod_type, Fin.sum_univ_two,
         Fin.sum_univ_four]
       fin_cases j <;> fin_cases k <;>
         simp_all [unknotEdges, DTetrahedron.standard, IntegralCharge.diag02]
     charge_even := fun m _ => even_sum_standard_charge m }⟩

end DTriangulation

