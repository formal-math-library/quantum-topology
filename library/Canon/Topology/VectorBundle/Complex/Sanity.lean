import Canon.Topology.VectorBundle.Complex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Bundle Complex Module

noncomputable section

namespace Bundle

section ComplexStructure

variable (B : Type*) [TopologicalSpace B]

/-- On the trivial real plane bundle `B × ℝ²`, `J(x, y) = (-y, x)` is a complex structure.
The plane `ℝ²` is `ℂ` with coordinates `(re, im)` (`Bundle.Trivial B (ℝ × ℝ)` would pick up the
Whitney-sum topology, as `fun _ => ℝ × ℝ` is a fibrewise product). -/
theorem exists_complexStructure_trivial_rotation :
    ∃ J : ComplexStructure ℂ (Bundle.Trivial B ℂ),
      ∀ b (x y : ℝ), J.toFun b ⟨x, y⟩ = ⟨-y, x⟩ := by
  refine ⟨⟨fun _ => LinearMap.mulLeft ℝ I, ?_, ?_⟩, fun _ x y => Complex.ext (by simp) (by simp)⟩
  · intro b v
    simp [← mul_assoc]
  · have hR : Continuous (LinearMap.mulLeft ℝ I : ℂ → ℂ) :=
      LinearMap.continuous_of_finiteDimensional _
    have hP : Continuous fun p : B × ℂ => (p.1, LinearMap.mulLeft ℝ I p.2) :=
      continuous_fst.prodMk (hR.comp continuous_snd)
    exact (Trivial.homeomorphProd B ℂ).isInducing.continuous_iff.2
      ((hP.comp (Trivial.homeomorphProd B ℂ).continuous).congr fun _ => rfl)

/-- Non-instance: a real line bundle over a nonempty base has no complex structure (`J` would be
multiplication by a real `c` with `c² = -1`). -/
theorem isEmpty_complexStructure_trivial_line [Nonempty B] :
    IsEmpty (ComplexStructure ℝ (Bundle.Trivial B ℝ)) := by
  refine ⟨fun J => ?_⟩
  obtain ⟨b⟩ := ‹Nonempty B›
  have key : ∀ x : ℝ, J.toFun b x = x * J.toFun b 1 := fun x => by
    simpa using map_smul (J.toFun b) x (1 : ℝ)
  have h := J.toFun_toFun b 1
  rw [key (J.toFun b 1)] at h
  nlinarith [mul_self_nonneg (J.toFun b 1)]

/-- Non-instance (continuity of `J`): on the trivial bundle `ℝ × ℂ`, the fibrewise complex
structure `J b v = i v` for `0 < b` and `J b v = -i v` otherwise is not one. Each `J b` is
`ℝ`-linear with `J b ∘ J b = -1`, but `J` jumps at `b = 0`, so it is not continuous on the total
space. -/
theorem not_exists_complexStructure_trivial_real_sign_change :
    ¬ ∃ J : ComplexStructure ℂ (Bundle.Trivial ℝ ℂ),
      ∀ b v, J.toFun b v = if 0 < b then I * v else -(I * v) := by
  rintro ⟨J, hJ⟩
  have hc : Continuous fun b : ℝ => J.toFun b 1 :=
    continuous_snd.comp ((Trivial.homeomorphProd ℝ ℂ).continuous.comp
      (J.continuous_totalSpace.comp ((Trivial.homeomorphProd ℝ ℂ).symm.continuous.comp
        (continuous_id.prodMk continuous_const))))
  have him : Continuous fun b : ℝ => (J.toFun b 1).im := continuous_im.comp hc
  obtain ⟨c, hc0⟩ := intermediate_value_univ (0 : ℝ) 1 him
    (show (0 : ℝ) ∈ Set.Icc _ _ by simp [hJ])
  simp only [hJ] at hc0
  split_ifs at hc0 <;> simp at hc0

end ComplexStructure

section FiberModule

variable {B F : Type*} {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)]

/-- In the complex structure on a fibre induced by `J`, multiplication by `i` is `J`. -/
theorem ComplexStructure.I_smul_eq (J : ComplexStructure F E) (b : B) (v : E b) :
    letI := J.fiberModule b
    (I : ℂ) • v = J.toFun b v := by
  have hJ : J.toFun b * J.toFun b = -1 := LinearMap.ext fun w => by simpa using J.toFun_toFun b w
  show Complex.liftAux (J.toFun b) hJ I v = J.toFun b v
  rw [Complex.liftAux_apply_I]

/-- In the complex structure on a fibre induced by `J`, a real scalar acts as on `ξ`. -/
theorem ComplexStructure.ofReal_smul_eq (J : ComplexStructure F E) (b : B) (r : ℝ) (v : E b) :
    letI := J.fiberModule b
    (r : ℂ) • v = r • v := by
  have hJ : J.toFun b * J.toFun b = -1 := LinearMap.ext fun w => by simpa using J.toFun_toFun b w
  show Complex.liftAux (J.toFun b) hJ (r : ℂ) v = r • v
  rw [Complex.liftAux_apply]
  simp

end FiberModule

section Trivial

variable (B : Type*) [TopologicalSpace B]

/-- Test (Mathlib's notion): the trivial bundle `B × ℂⁿ` is a complex `n`-plane bundle. -/
theorem vectorBundle_trivial_complex (n : ℕ) :
    VectorBundle ℂ (EuclideanSpace ℂ (Fin n)) (Bundle.Trivial B (EuclideanSpace ℂ (Fin n))) :=
  inferInstance

/-- The standard Hermitian norm `|z|² = Σ |zᵢ|²` on `B × ℂⁿ` is a Hermitian metric; its
Euclidean metric is the real part of the standard inner product of `ℂⁿ`. -/
theorem exists_hermitianMetric_trivial (n : ℕ) :
    ∃ g : HermitianMetric (EuclideanSpace ℂ (Fin n)) (Bundle.Trivial B (EuclideanSpace ℂ (Fin n))),
      ∀ b (v w : EuclideanSpace ℂ (Fin n)), g.inner b v w = inner ℝ v w := by
  obtain ⟨g, hcont, hg⟩ := IsContinuousRiemannianBundle.exists_continuous
    (F := EuclideanSpace ℂ (Fin n)) (E := Bundle.Trivial B (EuclideanSpace ℂ (Fin n)))
  refine ⟨⟨⟨g, ?_, ?_, ?_, hcont⟩, ?_⟩, fun b v w => (hg b v w).symm⟩
  · intro b v w
    rw [← hg, ← hg, real_inner_comm]
  · intro b v hv
    rw [← hg]
    exact real_inner_self_pos.2 hv
  · intro b
    refine Bornology.IsVonNBounded.subset (fun v hv => ?_)
      (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℂ (Fin n)) 1)
    have hv' : g b v v < 1 := hv
    rw [← hg, real_inner_self_eq_norm_sq] at hv'
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg v]
  · intro b v
    rw [← hg, ← hg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, norm_I,
      one_mul]

end Trivial

section HermitianMetric

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [VectorBundle ℂ F E]

/-- Multiplication by `i` preserves the Euclidean metric of a Hermitian metric:
`(iv) · (iw) = v · w` (the polarization of `|iv| = |v|`). -/
theorem HermitianMetric.inner_I_smul_I_smul (g : HermitianMetric F E) (b : B) (v w : E b) :
    g.inner b ((I : ℂ) • v) ((I : ℂ) • w) = g.inner b v w := by
  have h := g.inner_I_smul_self b (v + w)
  have hv := g.inner_I_smul_self b v
  have hw := g.inner_I_smul_self b w
  have s1 := g.symm b ((I : ℂ) • v) ((I : ℂ) • w)
  have s2 := g.symm b v w
  simp only [smul_add, map_add, _root_.add_apply] at h
  linarith

/-- Multiplication by `i` is skew for a Hermitian metric: `(iv) · w = -(v · iw)`. -/
theorem HermitianMetric.inner_I_smul_left (g : HermitianMetric F E) (b : B) (v w : E b) :
    g.inner b ((I : ℂ) • v) w = -g.inner b v ((I : ℂ) • w) := by
  have h := g.inner_I_smul_I_smul b v ((I : ℂ) • w)
  rw [smul_smul, I_mul_I, neg_one_smul, map_neg] at h
  linarith

/-- `⟨v, v⟩ = |v|²`, the Euclidean square norm `v · v` of `v` regarded as a complex number
(the imaginary part `v · iv` vanishes). -/
theorem HermitianMetric.hermitianInner_self (g : HermitianMetric F E) {b : B} (v : E b) :
    g.hermitianInner v v = (g.inner b v v : ℂ) := by
  have h := g.inner_I_smul_left b v v
  rw [g.symm b ((I : ℂ) • v) v] at h
  apply Complex.ext
  · rfl
  · simp only [HermitianMetric.hermitianInner, Complex.ofReal_im]
    linarith

/-- Milnor–Stasheff's convention: `⟨iv, w⟩ = i ⟨v, w⟩`, complex linear in the first variable
(Mathlib's `inner` is conjugate linear there). -/
theorem HermitianMetric.hermitianInner_I_smul_left (g : HermitianMetric F E) {b : B}
    (v w : E b) : g.hermitianInner ((I : ℂ) • v) w = I * g.hermitianInner v w := by
  apply Complex.ext <;>
    simp only [HermitianMetric.hermitianInner, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, g.inner_I_smul_left, smul_smul, I_mul_I, neg_one_smul, map_neg, neg_neg] <;>
    ring

/-- `⟨v, v⟩ = |v|²`, so `v` is orthogonal to itself if and only if `v = 0`. -/
theorem HermitianMetric.isOrtho_self_iff (g : HermitianMetric F E) {b : B} (v : E b) :
    g.IsOrtho v v ↔ v = 0 := by
  simp only [HermitianMetric.IsOrtho, HermitianMetric.hermitianInner, Complex.ext_iff,
    Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h, -⟩
    by_contra hv
    exact (g.pos b v hv).ne' h
  · rintro rfl
    simp

/-- `v` and `iv` are Hermitian orthogonal only for `v = 0`, although `v · iv = 0` always: Hermitian
orthogonality is not orthogonality for the Euclidean metric of `ω_ℝ`. -/
theorem HermitianMetric.isOrtho_I_smul_iff (g : HermitianMetric F E) {b : B} (v : E b) :
    g.IsOrtho v ((I : ℂ) • v) ↔ v = 0 := by
  simp only [HermitianMetric.IsOrtho, HermitianMetric.hermitianInner, Complex.ext_iff,
    Complex.zero_re, Complex.zero_im, smul_smul, I_mul_I, neg_one_smul, map_neg, neg_eq_zero]
  constructor
  · rintro ⟨-, h⟩
    by_contra hv
    exact (g.pos b v hv).ne' h
  · rintro rfl
    simp

/-- `v` is orthogonal to `w` if and only if `w` is orthogonal to `v`. -/
theorem HermitianMetric.isOrtho_comm (g : HermitianMetric F E) {b : B} (v w : E b) :
    g.IsOrtho v w ↔ g.IsOrtho w v := by
  simp only [HermitianMetric.IsOrtho, HermitianMetric.hermitianInner, Complex.ext_iff,
    Complex.zero_re, Complex.zero_im]
  rw [g.symm b w v, ← g.symm b ((I : ℂ) • v) w, g.inner_I_smul_left, neg_eq_zero]

end HermitianMetric

end Bundle

namespace Bundle

section InhabitantComplexStructure

/-- The complex structure on the trivial real plane bundle `ℝ × ℂ ≅ ℝ × ℝ²` given fibrewise by
multiplication by `i`, i.e. the rotation `J(x, y) = (-y, x)`. -/
def rotationJ : ComplexStructure ℂ (Bundle.Trivial ℝ ℂ) where
  toFun _ := LinearMap.mulLeft ℝ I
  toFun_toFun b v := by simp [← mul_assoc]
  continuous_totalSpace := by
    have hR : Continuous (LinearMap.mulLeft ℝ I : ℂ → ℂ) :=
      LinearMap.continuous_of_finiteDimensional _
    have hP : Continuous fun p : ℝ × ℂ => (p.1, LinearMap.mulLeft ℝ I p.2) :=
      continuous_fst.prodMk (hR.comp continuous_snd)
    exact (Trivial.homeomorphProd ℝ ℂ).isInducing.continuous_iff.2
      ((hP.comp (Trivial.homeomorphProd ℝ ℂ).continuous).congr fun _ => rfl)

/-- `rotationJ` is the rotation `J(x, y) = (-y, x)` of the plane `ℂ = ℝ²`. -/
theorem rotationJ_apply (b x y : ℝ) :
    rotationJ.toFun b ⟨x, y⟩ = ⟨-y, x⟩ :=
  Complex.ext (by simp [rotationJ]) (by simp [rotationJ])

/-- The canonical complex structure `J₀(u, v) = (u, iv)` on the tangent bundle `U × ℂⁿ` of an
open subset `U` of `ℂⁿ`, taken for `U = ℂ²` itself (`n = 2`), modelled as `Bundle.Trivial` (the
usual `DU = U × ℂⁿ`), not Mathlib's `TangentBundle`: the real `4`-plane bundle
`ℂ² × ℂ²` over `ℂ²`, with `J₀` multiplication by `i` in each fibre.
Original citation: Milnor, Stasheff, Characteristic Classes, §13.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Example 12.2.8(a), which equips the
tangent bundle of an open subset of `ℂⁿ` with this canonical complex structure. -/
def canonicalJ :
    ComplexStructure (EuclideanSpace ℂ (Fin 2))
      (Bundle.Trivial (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))) where
  toFun _ := (LinearMap.lsmul ℂ (EuclideanSpace ℂ (Fin 2)) I).restrictScalars ℝ
  toFun_toFun b v := by simp [smul_smul]
  continuous_totalSpace := by
    have hR : Continuous fun v : EuclideanSpace ℂ (Fin 2) => (I : ℂ) • v :=
      continuous_const_smul _
    have hP : Continuous fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) =>
        (p.1, (I : ℂ) • p.2) :=
      continuous_fst.prodMk (hR.comp continuous_snd)
    exact (Trivial.homeomorphProd _ _).isInducing.continuous_iff.2
      ((hP.comp (Trivial.homeomorphProd _ _).continuous).congr fun _ => rfl)

/-- Identification: `canonicalJ` is `J₀(u, v) = (u, iv)`, multiplication by `i` on each fibre. -/
theorem canonicalJ_apply (u v : EuclideanSpace ℂ (Fin 2)) :
    canonicalJ.toFun u v = (I : ℂ) • v :=
  rfl

/-- The defining formula of the complex multiplication, read at `canonicalJ`. The complex
structure makes each fibre a complex vector space by `(x + iy) v = x v + J(y v)` (the scalar
multiplication of the induced module `canonicalJ.fiberModule u`). The formula holds for every
`J : ComplexStructure F E`.
Original citation: Milnor, Stasheff, Characteristic Classes, §13.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, §2.2.5. -/
theorem canonicalJ_smul (u : EuclideanSpace ℂ (Fin 2))
    (v : Bundle.Trivial (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) u) (x y : ℝ) :
    (canonicalJ.fiberModule u).toDistribMulAction.toDistribSMul.toSMul.smul (x + y * I : ℂ) v =
      x • v + canonicalJ.toFun u (y • v) := by
  have hJ : canonicalJ.toFun u * canonicalJ.toFun u = -1 :=
    LinearMap.ext fun w => by simpa using canonicalJ.toFun_toFun u w
  show Complex.liftAux (canonicalJ.toFun u) hJ (x + y * I) v = _
  rw [Complex.liftAux_apply]
  simp [map_smul]

/-- In the complex multiplication induced by `canonicalJ`, `i` acts as the given `i` of `ℂ²`: it
acts by `J₀`, which is multiplication by `i`. -/
theorem canonicalJ_I_smul (u : EuclideanSpace ℂ (Fin 2))
    (v : Bundle.Trivial (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) u) :
    (canonicalJ.fiberModule u).toDistribMulAction.toDistribSMul.toSMul.smul I v =
      ((I : ℂ) • v : EuclideanSpace ℂ (Fin 2)) :=
  canonicalJ.I_smul_eq u v

/-- The first assertion at `canonicalJ`: the induced complex multiplication is the given
one of `ℂ²`. So 13.1 follows from `vectorBundle_trivial_complex` (not proved here).
Original citation: Milnor, Stasheff, Characteristic Classes, §13.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, §2.2.5. -/
theorem canonicalJ_fiberModule_smul (u : EuclideanSpace ℂ (Fin 2))
    (v : Bundle.Trivial (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) u) (z : ℂ) :
    (canonicalJ.fiberModule u).toDistribMulAction.toDistribSMul.toSMul.smul z v =
      (z • v : EuclideanSpace ℂ (Fin 2)) := by
  have h := canonicalJ_smul u v z.re z.im
  rw [Complex.re_add_im] at h
  rw [h, canonicalJ_apply]
  conv_rhs => rw [← Complex.re_add_im z]
  rw [add_smul, mul_comm, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- The degenerate complex structure on record: `J = 0` on the zero bundle `ℝ × ℝ⁰`, a complex
structure there. -/
def zeroJ : ComplexStructure (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 0))) where
  toFun _ := 0
  toFun_toFun _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  continuous_totalSpace :=
    continuous_id.congr fun _ =>
      TotalSpace.ext rfl (heq_of_eq (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _))

/-- Separation of the bundles, not of the structures: some `J₀ v ≠ 0` (true of every complex
structure on a nonzero bundle), while on the zero bundle `J v = 0` always. The law `J ∘ J = -1` is
separated by `not_exists_complexStructure_id`. -/
theorem canonicalJ_separates :
    (∃ u v, canonicalJ.toFun u v ≠ 0) ∧ ∀ b v, zeroJ.toFun b v = 0 := by
  refine ⟨⟨0, EuclideanSpace.single 0 1, ?_⟩, fun _ _ => rfl⟩
  rw [canonicalJ_apply, smul_ne_zero_iff]
  exact ⟨I_ne_zero, by simp⟩

/-- Failing competitor on the bundle of `canonicalJ`: the identity map is not a complex
structure (`J ∘ J = -1` fails at every nonzero vector). -/
theorem not_exists_complexStructure_id :
    ¬ ∃ J : ComplexStructure (EuclideanSpace ℂ (Fin 2))
      (Bundle.Trivial (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))),
      ∀ u v, J.toFun u v = v := by
  rintro ⟨J, hJ⟩
  have h := J.toFun_toFun 0 (EuclideanSpace.single 0 1)
  rw [hJ, hJ] at h
  have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
  norm_num at h2

end InhabitantComplexStructure

section InhabitantHermitianMetric

/-- The fibrewise inner product of the trivial Riemannian bundle `ℝ × ℂ²`, with its continuity
and agreement with `inner ℝ`. -/
theorem exists_inner_trivial :
    ∃ g : (Π x, Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2)) x →L[ℝ]
        Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2)) x →L[ℝ] ℝ),
      Continuous (fun x : ℝ ↦ TotalSpace.mk'
        (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ) x (g x)) ∧
      ∀ (x : ℝ) (v w : EuclideanSpace ℂ (Fin 2)), inner ℝ v w = g x v w :=
  IsContinuousRiemannianBundle.exists_continuous (F := EuclideanSpace ℂ (Fin 2))
    (E := Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2)))

/-- The standard Hermitian metric on the trivial complex `2`-plane bundle `ℝ × ℂ²`: its Euclidean
metric is `v · w = re ⟨v, w⟩`, the real part of the standard inner product of `ℂ²`, so that
`|v|² = |v₁|² + |v₂|²` and `|iv| = |v|`.
For the definition of a Hermitian metric see Milnor–Stasheff, Characteristic classes, §14,
'Hermitian Metrics', pdf p. 155. Compare Hatcher, Vector bundles and K-theory, §1.1,
printed p. 12, pdf p. 16. -/
def stdMetric :
    HermitianMetric (EuclideanSpace ℂ (Fin 2)) (Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2))) where
  inner := exists_inner_trivial.choose
  symm b v w := by
    rw [← exists_inner_trivial.choose_spec.2, ← exists_inner_trivial.choose_spec.2,
      real_inner_comm]
  pos b v hv := by
    rw [← exists_inner_trivial.choose_spec.2]
    exact real_inner_self_pos.2 hv
  isVonNBounded b := by
    refine Bornology.IsVonNBounded.subset (fun v hv => ?_)
      (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℂ (Fin 2)) 1)
    have hv' : exists_inner_trivial.choose b v v < 1 := hv
    rw [← exists_inner_trivial.choose_spec.2, real_inner_self_eq_norm_sq] at hv'
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg v]
  continuous := exists_inner_trivial.choose_spec.1
  inner_I_smul_self b v := by
    rw [← exists_inner_trivial.choose_spec.2, ← exists_inner_trivial.choose_spec.2,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, norm_I, one_mul]

/-- The Euclidean metric of `stdMetric` is the real inner product of `ℂ²`. -/
theorem stdMetric_inner (b : ℝ) (v w : EuclideanSpace ℂ (Fin 2)) :
    stdMetric.inner b v w = inner ℝ v w :=
  (exists_inner_trivial.choose_spec.2 b v w).symm

/-- Identification: the complex inner product of `stdMetric` is the standard Hermitian inner
product of `ℂ²` in Milnor–Stasheff's convention, `⟨v, w⟩ = Σ vᵢ w̄ᵢ`, i.e. Mathlib's
`⟪w, v⟫_ℂ`. -/
theorem stdMetric_hermitianInner (b : ℝ) (v w : EuclideanSpace ℂ (Fin 2)) :
    stdMetric.hermitianInner (b := b) v w = inner ℂ w v := by
  apply Complex.ext
  · show stdMetric.inner b v w = _
    rw [stdMetric_inner, real_inner_comm]
    exact real_inner_eq_re_inner ℂ w v
  · show stdMetric.inner b v ((I : ℂ) • w) = _
    rw [stdMetric_inner]
    refine (real_inner_eq_re_inner ℂ v ((I : ℂ) • w)).trans ?_
    rw [inner_smul_right]
    simp
    rw [← inner_conj_symm v w, Complex.conj_im, neg_neg]

/-- Clause (3) of the first assertion, at `stdMetric` (uniqueness is not stated): its
complex inner product satisfies `⟨v, v⟩ = |v|²`, here with `|v|` the norm of `ℂ²`.
Original citation: Milnor, Stasheff, Characteristic Classes, §14.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory. -/
theorem stdMetric_hermitianInner_self (b : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    stdMetric.hermitianInner (b := b) v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [stdMetric.hermitianInner_self, stdMetric_inner, real_inner_self_eq_norm_sq]

/-- Orthogonality at `stdMetric` uses the rank `2`: the basis vectors `e₀ = (1, 0)` and
`e₁ = (0, 1)` are orthogonal, while `e₀` and `i e₀` are not. The second half holds of every
Hermitian metric (`isOrtho_I_smul_iff`). -/
theorem stdMetric_isOrtho_single :
    stdMetric.IsOrtho (b := (0 : ℝ)) (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace.single 1 1) ∧
    ¬ stdMetric.IsOrtho (b := (0 : ℝ)) (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))
      ((I : ℂ) • EuclideanSpace.single 0 1) := by
  refine ⟨?_, ?_⟩
  · show stdMetric.hermitianInner _ _ = 0
    rw [stdMetric_hermitianInner]
    simp [EuclideanSpace.inner_single_left]
  · rw [stdMetric.isOrtho_I_smul_iff]
    simp

/-- The degenerate Hermitian metric on record: the metric on the zero bundle `ℝ × ℂ⁰`. -/
def zeroMetric :
    HermitianMetric (EuclideanSpace ℂ (Fin 0)) (Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 0))) :=
  (exists_hermitianMetric_trivial ℝ 0).choose

/-- Separation of the bundles, not of the metrics: every metric on `ℝ × ℂ²` has a vector of length
`1`, none on `ℝ × ℂ⁰` has. The clause `|iv| = |v|` is separated by
`not_exists_hermitianMetric_skewed`. -/
theorem stdMetric_separates :
    (∃ v, stdMetric.inner 0 v v = 1) ∧ ∀ b v, zeroMetric.inner b v v = 0 := by
  refine ⟨⟨EuclideanSpace.single 0 1, ?_⟩, fun b v => ?_⟩
  · rw [stdMetric_inner, real_inner_self_eq_norm_sq]
    simp
  · rw [Subsingleton.elim v 0]
    simp

/-- Failing competitor on the bundle of `stdMetric`: the Euclidean metric
`v · w + re v₁ · re w₁` (positive definite, and a `ContinuousRiemannianMetric` by
`exists_riemannianMetric_skewed`) is not part of any Hermitian metric, since `|iv| ≠ |v|` for it
at `v = (1, 0)`. -/
theorem not_exists_hermitianMetric_skewed :
    ¬ ∃ g : HermitianMetric (EuclideanSpace ℂ (Fin 2))
      (Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2))),
      ∀ b (v w : EuclideanSpace ℂ (Fin 2)),
        g.inner b v w = inner ℝ v w + (v 0).re * (w 0).re := by
  rintro ⟨g, hg⟩
  have h := g.inner_I_smul_self 0 (EuclideanSpace.single 0 1)
  rw [hg, hg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, norm_I,
    one_mul] at h
  simp at h

/-- The skewed competitor is a Euclidean metric of the underlying real bundle: on `ℝ × ℂ²`,
`v · w + re v₁ · re w₁` is a continuous Riemannian metric (it is not Hermitian, by
`not_exists_hermitianMetric_skewed`). -/
theorem exists_riemannianMetric_skewed :
    ∃ g : ContinuousRiemannianMetric (EuclideanSpace ℂ (Fin 2))
      (Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2))),
      ∀ b (v w : EuclideanSpace ℂ (Fin 2)),
        g.inner b v w = inner ℝ v w + (v 0).re * (w 0).re := by
  let L : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
    reCLM.comp ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ)
  have hL : ∀ v : EuclideanSpace ℂ (Fin 2), L v = (v 0).re := fun _ => rfl
  let I0 : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
  let B0 : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
    I0 + (ContinuousLinearMap.mul ℝ ℝ).bilinearComp L L
  have hB : ∀ v w, B0 v w = inner ℝ v w + (v 0).re * (w 0).re := fun _ _ => rfl
  refine ⟨⟨fun _ => B0, fun b v w => ?_, fun b v hv => ?_, fun b => ?_, ?_⟩, fun b v w => hB v w⟩
  · show B0 v w = B0 w v
    rw [hB, hB, real_inner_comm, mul_comm]
  · show 0 < B0 v v
    rw [hB]
    nlinarith [real_inner_self_pos.2 hv, mul_self_nonneg (v 0).re]
  · refine Bornology.IsVonNBounded.subset (fun v hv => ?_)
      (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℂ (Fin 2)) 1)
    have hv' : B0 v v < 1 := hv
    rw [hB, real_inner_self_eq_norm_sq] at hv'
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg v, mul_self_nonneg (v 0).re]
  · rw [continuous_iff_continuousAt]
    intro x
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    convert continuousAt_const (y := B0)
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]

/-- A Hermitian metric on `ℝ × ℂ²` that is not constant over the base: its Euclidean metric at
`b` is `(1 + b²) re ⟨v, w⟩`, so continuity in the base point is used in earnest. -/
theorem exists_hermitianMetric_trivial_scaled :
    ∃ g : HermitianMetric (EuclideanSpace ℂ (Fin 2))
      (Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2))),
      ∀ b (v w : EuclideanSpace ℂ (Fin 2)),
        g.inner b v w = (1 + b ^ 2) * inner ℝ v w := by
  let I0 : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
  have hB : ∀ (b : ℝ) v w, ((1 + b ^ 2) • I0) v w = (1 + b ^ 2) * inner ℝ v w :=
    fun _ _ _ => rfl
  have hpos : ∀ b : ℝ, 0 < 1 + b ^ 2 := fun b => by positivity
  refine ⟨⟨⟨fun b => (1 + b ^ 2) • I0, fun b v w => ?_, fun b v hv => ?_, fun b => ?_, ?_⟩,
    fun b v => ?_⟩, fun b v w => hB b v w⟩
  · show ((1 + b ^ 2) • I0) v w = ((1 + b ^ 2) • I0) w v
    rw [hB, hB, real_inner_comm]
  · show 0 < ((1 + b ^ 2) • I0) v v
    rw [hB]
    exact mul_pos (hpos b) (real_inner_self_pos.2 hv)
  · refine Bornology.IsVonNBounded.subset (fun v hv => ?_)
      (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℂ (Fin 2)) 1)
    have hv' : ((1 + b ^ 2) • I0) v v < 1 := hv
    rw [hB, real_inner_self_eq_norm_sq] at hv'
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg v, sq_nonneg b, sq_nonneg ‖v‖]
  · have hc : Continuous fun y : ℝ => (1 + y ^ 2) • I0 :=
      ((continuous_const.add (continuous_pow 2)).smul continuous_const)
    rw [continuous_iff_continuousAt]
    intro x
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, hc.continuousAt.congr (Filter.Eventually.of_forall fun y => ?_)⟩
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  · show ((1 + b ^ 2) • I0) ((I : ℂ) • v) ((I : ℂ) • v) = ((1 + b ^ 2) • I0) v v
    rw [hB, hB, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, norm_I,
      one_mul]

end InhabitantHermitianMetric

end Bundle

