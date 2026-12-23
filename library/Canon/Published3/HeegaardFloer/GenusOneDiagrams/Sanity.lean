/-
Tests for the standard pointed Heegaard diagrams of genus one.
-/
import Canon.Lemmas.HeegaardFloer.LensTorus
import Canon.Lemmas.Links3.HeegaardFloer.GenusOneDiagramPairs
import Canon.Models.FurtherTheory.TrefoilDiagram.Splitting
import Canon.Models.FloerAnalysis.SineBigonClass
import Canon.Models.FloerAnalysis.SphereCircleFinger
import Canon.Published3.HeegaardFloer.GenusOneDiagrams

/-!
# Tests for the standard diagrams of genus one

* The circles of `lensDiagram p q` meet in `p` points, and bound discs in the two solid tori of a
  lens space.
* `circleSphereDiagram` has two generators, is admissible, and is a diagram of `S² × S¹`.
* `threeCrossingDiagram` has three generators and is a diagram of the three-sphere; its basepoint
  lies outside the two bigons.
* The diagram `lensDiagram 1 0` is the standard diagram of the three-sphere, and
  `circleSphereDiagram` is the standard diagram of `S¹ × S²` with two bigons.
-/

namespace Published3.GenusOneDiagramsSanity

open scoped Manifold ContDiff Real
open Set Metric HeegaardFloer FloerAnalysis

/-- In genus one the generators are the common points of the two circles. -/
theorem card_generator (c c' : Fin 1 → Circle → AngleTorus) :
    Nat.card ↥(torus (range ∘ c) ∩ torus (range ∘ c')) =
      Nat.card ↥(range (c 0) ∩ range (c' 0)) := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun x : ↥(range (c 0) ∩ range (c' 0)) => (⟨SineBigon.single x.1,
      SineBigon.single_mem_torus_iff.2 x.2.1, SineBigon.single_mem_torus_iff.2 x.2.2⟩ :
        ↥(torus (range ∘ c) ∩ torus (range ∘ c')))) ⟨fun x y h => Subtype.ext
      (SineBigon.single_injective (congrArg Subtype.val h)), fun x => ?_⟩)).symm
  obtain ⟨⟨y, hy, he⟩, hx⟩ := x.2
  have he' : SineBigon.single (y 0) = x.1 := by
    rw [← he]
    exact congrArg SymmetricProductSpace.mk (funext fun k => by rw [Subsingleton.elim k 0])
  exact ⟨⟨y 0, hy 0, SineBigon.single_mem_torus_iff.1 (he' ▸ hx)⟩, Subtype.ext he'⟩

/-! ### Lens spaces -/

section Lens

variable {p : ℕ} {q : ℤ} (hp : p ≠ 0) (hq : IsCoprime (p : ℤ) q)

/-- The upper circle of the diagram of a lens space is the line `p x + q y = 0`. -/
theorem mem_upper_lensDiagram_iff (i : Fin 1) (x : AngleTorus) :
    x ∈ range ((lensDiagram p q hp hq).upper i) ↔ x.1 ^ (p : ℤ) * x.2 ^ q = 1 :=
  TorusCurve.mem_range_straight_iff hq

/-- The two circles of the diagram of a lens space meet in `p` points. -/
theorem card_generator_lensDiagram :
    Nat.card (lensDiagram p q hp hq).Generator = p := by
  have : NeZero p := ⟨hp⟩
  have e : rootsOfUnity p Circle ≃ ↥(range ((lensDiagram p q hp hq).lower (0 : Fin 1)) ∩
      range ((lensDiagram p q hp hq).upper (0 : Fin 1))) :=
    { toFun := fun ζ => ⟨AngleTorus.mk (ζ : Circleˣ) 1, ⟨_, rfl⟩,
        (mem_upper_lensDiagram_iff hp hq 0 _).2 (by
          have h := congrArg Units.val ((mem_rootsOfUnity p (ζ : Circleˣ)).1 ζ.2)
          simpa [AngleTorus.mk] using h)⟩
      invFun := fun x => rootsOfUnity.mkOfPowEq x.1.1 (by
        obtain ⟨u, hu⟩ := x.2.1
        have h := (mem_upper_lensDiagram_iff hp hq 0 _).1 x.2.2
        rwa [show x.1.2 = 1 from (congrArg Prod.snd hu).symm, one_zpow, mul_one,
          zpow_natCast] at h)
      left_inv := fun ζ => Subtype.ext (Units.ext rfl)
      right_inv := fun x => Subtype.ext (by
        obtain ⟨u, hu⟩ := x.2.1
        have h1 : (1 : Circle) = x.1.2 := congrArg Prod.snd hu
        exact Prod.ext rfl h1) }
  exact (card_generator _ _).trans ((Nat.card_congr e).symm.trans ((Nat.card_congr
    (rootsOfUnityCircleEquiv p).toEquiv).trans (Complex.card_rootsOfUnity p)))

/-- A `p`-th root of unity is a power of `exp (2πi/p)`. -/
theorem exists_eq_zpow (hp : p ≠ 0) {u : Circle} (hu : u ^ (p : ℤ) = 1) :
    ∃ j : ℤ, u = Circle.exp (2 * π / p) ^ j := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective u
  rw [← Circle.exp_zsmul, Circle.exp_eq_one] at hu
  obtain ⟨n, hn⟩ := hu
  refine ⟨n, ?_⟩
  rw [← Circle.exp_zsmul]
  congr 1
  rw [zsmul_eq_mul, Int.cast_natCast] at hn
  rw [zsmul_eq_mul]
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  field_simp
  linarith

/-- Two points of the Clifford torus have one image in the lens space when they differ by a power
of the generator. -/
theorem mk_sphereTorusPoint_eq_iff {r : ℤ} (u v u' v' : Circle) :
    Manifold3.LensSpace.mk p r (LensTorus.sphereTorusPoint u v) =
        Manifold3.LensSpace.mk p r (LensTorus.sphereTorusPoint u' v') ↔
      ∃ k : ℤ, u' = Circle.exp (2 * π / p) ^ k * u ∧
        v' = Circle.exp (2 * π / p) ^ (r * k) * v := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  rw [LensTorus.mk_eq_iff]
  refine exists_congr fun k => and_congr ?_ ?_
  · simp only [LensTorus.sphereTorusPoint, Manifold3.ComplexSphere.mk_zero]
    rw [← mul_div_assoc, div_left_inj' h2, ← Circle.coe_mul, Circle.coe_inj]
  · simp only [LensTorus.sphereTorusPoint, Manifold3.ComplexSphere.mk_one]
    rw [← mul_div_assoc, div_left_inj' h2, ← Circle.coe_mul, Circle.coe_inj]

/-- The diagram `lensDiagram p q` is a diagram of the lens space `L(p, r)` with `q r ≡ 1` modulo
`p`: the torus embeds as the standard Heegaard torus so that the lower and the upper circle bound
discs in the two solid tori. -/
theorem exists_isHeegaardDiagram_lensDiagram {r : ℤ} (hr : (p : ℤ) ∣ q * r - 1)
    [T2Space (Manifold3.LensSpace p r)] :
    ∃ ι : AngleTorus → Manifold3.LensSpace p r, Topology.IsEmbedding ι ∧
      Manifold3.IsHeegaardDiagram 1 (LensTorus.lowerPiece p r) (LensTorus.upperPiece p r)
        (fun i u => ι ((lensDiagram p q hp hq).lower i u))
        fun j u => ι ((lensDiagram p q hp hq).upper j u) := by
  have : NeZero p := ⟨hp⟩
  obtain ⟨c, hc⟩ := hr
  have hr' : IsCoprime (p : ℤ) r := ⟨-c, q, by linarith⟩
  have hζ : Circle.exp (2 * π / p) ^ (p : ℤ) = 1 := by
    rw [zpow_natCast, Circle.exp_two_pi_div_pow_self]
  let κ : C(Circle × Circle, AngleTorus) :=
    ⟨fun w => AngleTorus.mk (w.1 * w.2 ^ (-q)) (w.2 ^ (p : ℤ)), AngleTorus.continuous_mk
      (continuous_fst.mul (continuous_snd.zpow _)) (continuous_snd.zpow _)⟩
  have hκ : Function.Surjective κ := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := Circle.exp_surjective y
    refine ⟨(x * Circle.exp (a / p) ^ q, Circle.exp (a / p)), Prod.ext ?_ ?_⟩
    · change x * Circle.exp (a / p) ^ q * Circle.exp (a / p) ^ (-q) = x
      rw [zpow_neg, mul_inv_cancel_right]
    · change Circle.exp (a / p) ^ (p : ℤ) = Circle.exp a
      rw [← Circle.exp_zsmul, zsmul_eq_mul, Int.cast_natCast,
        mul_div_cancel₀ a (Nat.cast_ne_zero.2 hp)]
  have hκq : Topology.IsQuotientMap κ :=
    κ.continuous.isClosedMap.isQuotientMap κ.continuous hκ
  let g : C(Circle × Circle, Manifold3.LensSpace p r) :=
    ⟨fun w => Manifold3.LensSpace.mk p r (LensTorus.sphereTorusPoint w.1 w.2),
      LensTorus.isQuotientMap_mk.continuous.comp LensTorus.continuous_sphereTorusPoint⟩
  have hfib : ∀ w w', κ w = κ w' ↔ g w = g w' := by
    rintro ⟨u, v⟩ ⟨u', v'⟩
    rw [show g (u, v) = g (u', v') ↔ ∃ k : ℤ, u' = Circle.exp (2 * π / p) ^ k * u ∧
      v' = Circle.exp (2 * π / p) ^ (r * k) * v from mk_sphereTorusPoint_eq_iff u v u' v']
    constructor
    · intro h
      have h1 : u * v ^ (-q) = u' * v' ^ (-q) := congrArg Prod.fst h
      have h2 : v ^ (p : ℤ) = v' ^ (p : ℤ) := congrArg Prod.snd h
      obtain ⟨j, hj⟩ := exists_eq_zpow hp (u := v' / v) (by rw [div_zpow, h2, div_self'])
      have hv : v' = Circle.exp (2 * π / p) ^ j * v := by rw [← hj, div_mul_cancel]
      refine ⟨q * j, ?_, ?_⟩
      · rw [hv, mul_zpow, ← zpow_mul, ← mul_assoc, mul_left_inj] at h1
        rw [h1, mul_left_comm, ← zpow_add, show q * j + j * -q = 0 by ring, zpow_zero, mul_one]
      · rw [hv, show r * (q * j) = p * (c * j) + j by linear_combination j * hc, zpow_add,
          zpow_mul, hζ, one_zpow, one_mul]
    · rintro ⟨k, rfl, rfl⟩
      refine Prod.ext ?_ ?_
      · change u * v ^ (-q) = Circle.exp (2 * π / p) ^ k * u *
          (Circle.exp (2 * π / p) ^ (r * k) * v) ^ (-q)
        rw [mul_zpow, ← zpow_mul, mul_mul_mul_comm, ← zpow_add,
          show k + r * k * -q = p * (-c * k) by linear_combination -k * hc, zpow_mul, hζ, one_zpow,
          one_mul]
      · change v ^ (p : ℤ) = (Circle.exp (2 * π / p) ^ (r * k) * v) ^ (p : ℤ)
        rw [mul_zpow, ← zpow_mul, mul_comm (r * k), zpow_mul, hζ, one_zpow, one_mul]
  have hfac : Function.FactorsThrough g κ := fun w w' h => (hfib w w').1 h
  have hι (w) : hκq.lift g hfac (κ w) = g w := DFunLike.congr_fun (hκq.lift_comp g hfac) w
  refine ⟨hκq.lift g hfac, ((hκq.lift g hfac).continuous.isClosedEmbedding
    fun x y h => ?_).isEmbedding, ?_⟩
  · obtain ⟨w, rfl⟩ := hκ x
    obtain ⟨w', rfl⟩ := hκ y
    rw [hι, hι] at h
    exact (hfib w w').2 h
  · have h1 (u) : AngleTorus.mk u 1 = κ (u, 1) :=
      Prod.ext (show u = u * 1 ^ (-q) by simp) (one_zpow _).symm
    have h2 (u) : AngleTorus.mk (u ^ (-q)) (u ^ (p : ℤ)) = κ (1, u) := Prod.ext (one_mul _).symm rfl
    convert LensTorus.isHeegaardDiagram hr' using 3 with i u j u
    · exact (congrArg _ (h1 u)).trans (hι (u, 1))
    · exact (congrArg _ (h2 u)).trans (hι (1, u))

/-- For `p = 1` and `q = 0` the circles are a meridian and a longitude. -/
theorem lensDiagram_one_zero (i : Fin 1) (u : Circle) :
    (lensDiagram 1 0 one_ne_zero isCoprime_one_left).lower i u = AngleTorus.mk u 1 ∧
      (lensDiagram 1 0 one_ne_zero isCoprime_one_left).upper i u = AngleTorus.mk 1 u :=
  ⟨rfl, Prod.ext (by simp [lensDiagram, AngleTorus.mk]) (by simp [lensDiagram, AngleTorus.mk])⟩

/-- They bound discs in the two solid tori of the three-sphere. -/
theorem isHeegaardDiagram_lensDiagram_one_zero :
    Manifold3.IsHeegaardDiagram 1 solidTorusLe solidTorusGe
      (fun i u => FurtherTheory.TrefoilDiagram.embedding
        ((lensDiagram 1 0 one_ne_zero isCoprime_one_left).lower i u))
      fun j u => FurtherTheory.TrefoilDiagram.embedding
        ((lensDiagram 1 0 one_ne_zero isCoprime_one_left).upper j u) := by
  obtain ⟨α, β, hα, hβ⟩ := Manifold3.exists_clifford_circles 1 1
  have hd : Manifold3.IsHeegaardDiagram 1 solidTorusLe solidTorusGe α β :=
    Manifold3.isHeegaardDiagram_clifford_sphere 1 1 hα hβ
  convert hd using 3 with i u j u <;> apply Subtype.ext
  · rw [(lensDiagram_one_zero i u).1, hα, FurtherTheory.TrefoilDiagram.isCliffordEmbedding]
  · rw [(lensDiagram_one_zero j u).2, hβ, FurtherTheory.TrefoilDiagram.isCliffordEmbedding]

end Lens

/-! ### The product of the circle and the two-sphere -/

/-- The two circles of the diagram of `S¹ × S²` meet in two points. -/
theorem card_generator_circleSphereDiagram : Nat.card circleSphereDiagram.Generator = 2 := by
  refine (card_generator _ _).trans ((Nat.card_coe_set_eq _).trans (Set.ncard_eq_two.2
    ⟨AngleTorus.mk 1 1, AngleTorus.mk 1 (Circle.exp π),
      fun h => GenusOneDiagrams.exp_pi_ne_one (congrArg Prod.snd h).symm, ?_⟩))
  ext q
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, rfl⟩, v, hv⟩
    obtain rfl : v = u := congrArg Prod.snd hv
    have him : (v : ℂ).im = 0 := by
      have hle := abs_le.1 ((Complex.abs_im_le_norm (v : ℂ)).trans_eq (Circle.norm_coe _))
      have h := congrArg (fun u : Circle => (u : ℂ).arg)
        (show Circle.exp (v : ℂ).im = 1 from congrArg Prod.fst hv)
      simpa only [Circle.arg_exp (show -π < (v : ℂ).im by linarith [Real.pi_gt_three])
        (show (v : ℂ).im ≤ π by linarith [Real.pi_gt_three]), Circle.coe_one,
        Complex.arg_one] using h
    have hn := Circle.normSq_coe v
    rw [Complex.normSq_apply, him, mul_zero, add_zero] at hn
    rcases mul_self_eq_one_iff.1 hn with h | h
    · exact Or.inl (Prod.ext rfl (Circle.ext (Complex.ext h him)))
    · refine Or.inr (Prod.ext rfl (Circle.ext (Complex.ext (h.trans ?_) (him.trans ?_)))) <;>
        simp [AngleTorus.mk, Circle.coe_exp]
  · rintro (rfl | rfl) <;>
      exact ⟨⟨_, rfl⟩, ⟨_, Prod.ext (show Circle.exp _ = 1 by simp [Circle.coe_exp]) rfl⟩⟩

/-- The diagram of `S¹ × S²` is admissible. -/
theorem isAdmissible_circleSphereDiagram : circleSphereDiagram.IsAdmissible :=
  GenusOneDiagrams.isAdmissible_bigonDiagram

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold in
/-- The diagram is one of the product of the sphere and the circle: the torus embeds as the product
of the equator and the circle so that both circles bound discs on both sides. -/
theorem isPointedHeegaardDiagram_circleSphereDiagram :
    ∃ ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle, Topology.IsEmbedding ι ∧
      Manifold3.IsPointedHeegaardDiagram 1 1 Manifold3.SphereCircle.lower
        Manifold3.SphereCircle.upper (fun i u => ι (circleSphereDiagram.lower i u))
        (fun j u => ι (circleSphereDiagram.upper j u)) fun m => ι (circleSphereDiagram.w m) := by
  have hi : Function.Injective fun x : AngleTorus => Manifold3.SphereCircle.equator x.1 x.2 := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    obtain rfl : x = x' := congrArg Prod.snd h
    exact Prod.ext rfl (Manifold3.SphereCircle.equator_injective x h)
  refine ⟨_, ((Manifold3.SphereCircle.continuous_equator.comp (AngleTorus.continuous_fst.prodMk
    AngleTorus.continuous_snd)).isClosedEmbedding hi).isEmbedding,
    SphereCircleFinger.isPointedHeegaardDiagram ⟨Manifold3.SphereCircle.equator_mem _ _, ?_⟩⟩
  rintro (h | h)
  · obtain ⟨_, u, hu⟩ := Manifold3.mem_circleSet.1 h
    exact GenusOneDiagrams.secondPoint_ne_one (congrArg Prod.snd hu).symm
  · obtain ⟨i, u, hu⟩ := Manifold3.mem_circleSet.1 h
    exact GenusOneDiagrams.secondPoint_notMem_upper (Manifold3.mem_circleSet.2 ⟨i, u, hi hu⟩)

/-! ### Three crossings -/

/-- The common points of the two sine waves are `(0, 0)`, `(π/2, π/2)` and `(-π/2, -π/2)`. -/
theorem inter_threeCrossingDiagram (i j : Fin threeCrossingDiagram.d) :
    range (threeCrossingDiagram.lower i) ∩ range (threeCrossingDiagram.upper j) =
      ({AngleTorus.mk 1 1, AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp (π / 2)),
        AngleTorus.mk (Circle.exp (-(π / 2))) (Circle.exp (-(π / 2)))} : Set AngleTorus) := by
  change range (fun u : Circle => AngleTorus.mk u (Circle.exp (π / 2 * (u : ℂ).im))) ∩
    range (fun u : Circle => AngleTorus.mk (Circle.exp (π / 2 * (u : ℂ).im)) u) = _
  ext q
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, rfl⟩, v, hv⟩
    have h1 : Circle.exp (π / 2 * (v : ℂ).im) = u := congrArg Prod.fst hv
    have h2 : v = Circle.exp (π / 2 * (u : ℂ).im) := congrArg Prod.snd hv
    have hx : π / 2 * (v : ℂ).im = π / 2 * Real.sin (π / 2 * (u : ℂ).im) := by
      conv_lhs => rw [h2, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hy : π / 2 * (u : ℂ).im = π / 2 * Real.sin (π / 2 * (v : ℂ).im) := by
      conv_lhs => rw [← h1, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    obtain ⟨hxy, h0⟩ := TorusCurve.eq_of_wave_eq hx hy
    have hq (r : ℝ) (h : π / 2 * (v : ℂ).im = r) :
        AngleTorus.mk u (Circle.exp (π / 2 * (u : ℂ).im)) =
          AngleTorus.mk (Circle.exp r) (Circle.exp r) :=
      Prod.ext (h1.symm.trans (congrArg _ h)) (congrArg Circle.exp (hxy.symm.trans h))
    rcases h0 with h0 | h0 | h0
    · exact Or.inl ((hq _ h0).trans (by rw [Circle.exp_zero]))
    · exact Or.inr (Or.inl (hq _ h0))
    · exact Or.inr (Or.inr (hq _ h0))
  · have key : ∀ r : ℝ, Circle.exp (π / 2 * Real.sin r) = Circle.exp r →
        AngleTorus.mk (Circle.exp r) (Circle.exp r) ∈
            range (threeCrossingDiagram.lower (0 : Fin 1)) ∧
          AngleTorus.mk (Circle.exp r) (Circle.exp r) ∈
            range (threeCrossingDiagram.upper (0 : Fin 1)) := by
      intro r hr
      have h : Circle.exp (π / 2 * ((Circle.exp r : Circle) : ℂ).im) = Circle.exp r := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hr]
      exact ⟨⟨Circle.exp r, Prod.ext rfl h⟩, ⟨Circle.exp r, Prod.ext h rfl⟩⟩
    rintro (rfl | rfl | rfl)
    · rw [← Circle.exp_zero]
      exact key 0 (by simp)
    · exact key _ (by simp)
    · exact key _ (by simp)

/-- The two sine waves meet in three points. -/
theorem card_generator_threeCrossingDiagram : Nat.card threeCrossingDiagram.Generator = 3 := by
  have h := Real.pi_pos
  have ne : ∀ {x y : ℝ}, x ≠ y → |x - y| < 2 * π →
      AngleTorus.mk (Circle.exp x) (Circle.exp x) ≠ AngleTorus.mk (Circle.exp y) (Circle.exp y) :=
    fun h h' he => GenusOneDiagrams.exp_ne_exp h h' (congrArg Prod.fst he)
  have e : AngleTorus.mk 1 1 = AngleTorus.mk (Circle.exp 0) (Circle.exp 0) := by
    rw [Circle.exp_zero]
  refine (card_generator _ _).trans ((Nat.card_coe_set_eq _).trans (Set.ncard_eq_three.2
    ⟨_, _, _, ?_, ?_, ?_, inter_threeCrossingDiagram (0 : Fin 1) (0 : Fin 1)⟩))
  · rw [e]
    exact ne (by linarith) (by rw [abs_lt]; constructor <;> linarith)
  · rw [e]
    exact ne (by linarith) (by rw [abs_lt]; constructor <;> linarith)
  · exact ne (by linarith) (by rw [abs_lt]; constructor <;> linarith)

/-- The diagram is one of the three-sphere: under the standard embedding of the torus, the circles
bound discs in the two solid tori of the sphere. -/
theorem isHeegaardDiagram_threeCrossingDiagram :
    Manifold3.IsHeegaardDiagram 1 solidTorusLe solidTorusGe
      (fun i u => FurtherTheory.TrefoilDiagram.embedding (threeCrossingDiagram.lower i u))
      fun j u => FurtherTheory.TrefoilDiagram.embedding (threeCrossingDiagram.upper j u) := by
  open FurtherTheory.TrefoilDiagram in
  obtain ⟨α, β, hα, hβ⟩ := Manifold3.exists_clifford_circles 1 1
  have hd : Manifold3.IsHeegaardDiagram 1 solidTorusLe solidTorusGe α β :=
    Manifold3.isHeegaardDiagram_clifford_sphere 1 1 hα hβ
  have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  obtain ⟨e1, e2⟩ := image_solidTorus (shear (π / 2)) fun x => shearMap_sq _ x.1
  obtain ⟨f1, f2⟩ := image_solidTorus (swappedShear (π / 2)) (swappedShear_sq _)
  have d := ((hd.map_lower (shear (π / 2)) e1 e2).symm.map_lower (swappedShear (π / 2)) f2 f1).symm
  convert d using 3 with i u j u
  · apply Subtype.ext
    change _ = shearMap (π / 2) (α i u)
    rw [hα]
    change (embedding (AngleTorus.mk u (Circle.exp (π / 2 * (u : ℂ).im)))).1 = _
    rw [isCliffordEmbedding, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ext k
    fin_cases k <;> simp [shearMap, mul_div_cancel₀ _ hs2] <;> ring
  · apply Subtype.ext
    have h : (swappedShear (π / 2) (β j u)).1 =
        !₂[shearMap (π / 2) (Kirby.swapSphere (β j u)) 2,
          shearMap (π / 2) (Kirby.swapSphere (β j u)) 3,
          shearMap (π / 2) (Kirby.swapSphere (β j u)) 0,
          shearMap (π / 2) (Kirby.swapSphere (β j u)) 1] := Kirby.coe_swapSphere _
    rw [Kirby.coe_swapSphere, hβ] at h
    rw [h]
    change (embedding (AngleTorus.mk (Circle.exp (π / 2 * (u : ℂ).im)) u)).1 = _
    rw [isCliffordEmbedding, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ext k
    fin_cases k <;> simp [shearMap, mul_div_cancel₀ _ hs2] <;> ring

/-- The frontier of the bigon between the crossings `(0, 0)` and `(επ/2, επ/2)`, for `ε = 1` or
`ε = -1`, lies on the two circles. -/
theorem frontier_bigon_subset {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    frontier ((fun p : ℝ × ℝ => AngleTorus.mk (Circle.exp p.1) (Circle.exp p.2)) ''
      {p | ε * p.2 < π / 2 * Real.sin (ε * p.1) ∧ ε * p.1 < π / 2 * Real.sin (ε * p.2) ∧
        0 < ε * p.1 ∧ 0 < ε * p.2}) ⊆
      range (threeCrossingDiagram.lower (0 : Fin 1)) ∪
        range (threeCrossingDiagram.upper (0 : Fin 1)) := by
  set f : ℝ × ℝ → AngleTorus := fun p => AngleTorus.mk (Circle.exp p.1) (Circle.exp p.2) with hf
  set S := {p : ℝ × ℝ | ε * p.2 < π / 2 * Real.sin (ε * p.1) ∧
    ε * p.1 < π / 2 * Real.sin (ε * p.2) ∧ 0 < ε * p.1 ∧ 0 < ε * p.2} with hS
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hfo : IsOpenMap f :=
    isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap
  have hSo : IsOpen S := by
    simp only [hS, ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter ((isOpen_lt (by fun_prop)
      (by fun_prop)).inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (by fun_prop))))
  set K := {p : ℝ × ℝ | ε * p.2 ≤ π / 2 * Real.sin (ε * p.1) ∧
    ε * p.1 ≤ π / 2 * Real.sin (ε * p.2) ∧ 0 ≤ ε * p.1 ∧ 0 ≤ ε * p.2} with hK
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset
      (isCompact_Icc (a := ((-2, -2) : ℝ × ℝ)) (b := (2, 2))) ?_ ?_
    · simp only [hK, ofPred_and]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
        (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop))))
    · rintro ⟨a, b⟩ ⟨h1, h2, h3, h4⟩
      have := Real.sin_le_one (ε * a)
      have := Real.sin_le_one (ε * b)
      have := Real.pi_lt_d2
      simp only at h1 h2 h3 h4
      rcases hε with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;>
        nlinarith [Real.pi_pos]
  have hfc : Continuous f := AngleTorus.continuous_mk (Circle.exp.continuous.comp continuous_fst)
    (Circle.exp.continuous.comp continuous_snd)
  rintro q hq
  rw [(hfo S hSo).frontier_eq] at hq
  have hSK : S ⊆ K := fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  obtain ⟨⟨a, b⟩, ⟨h1, h2, h3, h4⟩, rfl⟩ :=
    closure_minimal (image_mono hSK) (hKc.image hfc).isClosed hq.1
  simp only at h1 h2 h3 h4
  have hsin (x : ℝ) : π / 2 * Real.sin (ε * x) = ε * (π / 2 * Real.sin x) := by
    rcases hε with rfl | rfl <;> simp
  have hl (h : b = π / 2 * Real.sin a) :
      f (a, b) ∈ range (threeCrossingDiagram.lower (0 : Fin 1)) :=
    ⟨Circle.exp a, Prod.ext rfl (by
      change Circle.exp (π / 2 * ((Circle.exp a : Circle) : ℂ).im) = Circle.exp b
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, h])⟩
  have hu (h : a = π / 2 * Real.sin b) :
      f (a, b) ∈ range (threeCrossingDiagram.upper (0 : Fin 1)) :=
    ⟨Circle.exp b, Prod.ext (by
      change Circle.exp (π / 2 * ((Circle.exp b : Circle) : ℂ).im) = Circle.exp a
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, h]) rfl⟩
  have hcancel {x y : ℝ} (h : ε * x = ε * y) : x = y := by
    have := congrArg (ε * ·) h
    simpa [← mul_assoc, hε2] using this
  by_contra hn
  rw [mem_union, not_or] at hn
  have n1 : ε * b ≠ π / 2 * Real.sin (ε * a) := fun h => hn.1 (hl (hcancel (h.trans (hsin a))))
  have n2 : ε * a ≠ π / 2 * Real.sin (ε * b) := fun h => hn.2 (hu (hcancel (h.trans (hsin b))))
  have p1 : 0 < ε * a := h3.lt_of_ne fun h => by
    rw [← h, Real.sin_zero, mul_zero] at h1 n1
    exact n1 (le_antisymm h1 h4)
  have p2 : 0 < ε * b := h4.lt_of_ne fun h => by
    rw [← h, Real.sin_zero, mul_zero] at h2 n2
    exact n2 (le_antisymm h2 h3)
  exact hq.2 ⟨(a, b), ⟨h1.lt_of_ne n1, h2.lt_of_ne n2, p1, p2⟩, rfl⟩

/-- The basepoint lies outside the two bigons. -/
theorem basepoint_notMem_bigon {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (m : Fin threeCrossingDiagram.k) :
    threeCrossingDiagram.w m ∉
      (fun p : ℝ × ℝ => AngleTorus.mk (Circle.exp p.1) (Circle.exp p.2)) ''
        {p | ε * p.2 < π / 2 * Real.sin (ε * p.1) ∧ ε * p.1 < π / 2 * Real.sin (ε * p.2) ∧
          0 < ε * p.1 ∧ 0 < ε * p.2} := by
  rintro ⟨⟨a, b⟩, ⟨-, h, h', -⟩, he⟩
  simp only at h h'
  have h1 := Real.sin_le_one (ε * b)
  have h2 := Real.pi_pos
  refine GenusOneDiagrams.exp_ne_exp ?_ ?_ (congrArg Prod.fst he : Circle.exp a = Circle.exp π) <;>
    rcases hε with rfl | rfl
  · nlinarith
  · intro h3
    linarith
  · rw [abs_lt]
    constructor <;> nlinarith
  · rw [abs_lt]
    constructor <;> nlinarith

/-- For `p = 1` and `q = 0` the diagram is the standard diagram of the three-sphere. -/
theorem lensDiagram_eq_sphere : ∃ h h', lensDiagram 1 0 one_ne_zero isCoprime_one_left =
    Published2.GenusOneDiagram.sphere 1 1 (AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp π)) h
      h' :=
  ⟨_, _, Published3.lensDiagram_one_zero⟩

/-- The diagram of `S¹ × S²` is the standard one with two bigons. -/
theorem circleSphereDiagram_eq_bigon :
    ∃ p h, circleSphereDiagram = Published2.GenusOneDiagram.bigon p h :=
  ⟨_, _, Published3.circleSphereDiagram_eq_bigon⟩

end Published3.GenusOneDiagramsSanity
