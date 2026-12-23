import Canon.Topology.Knot.Concordance.Topological
import Canon.Lemmas.Knot.GreatCircleCylinder
import Canon.Lemmas.Knot.ProductCylinder
import Canon.Lemmas.Knot.CircleReparam
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-- The unit sphere `S³` of `ℝ⁴`. -/
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Knot.TopologicalConcordanceSanity

open Set Topology

/-- The doubled loop `δ z = γ (z²)` of the great circle `γ z = (Re z, Im z, 0, 0)`, a map of the
circle that is two-to-one. -/
noncomputable def δ : Fin 1 × Circle → 𝕊³ := fun p => GreatCircleCylinder.γpt (p.2 ^ 2)

/-- A locally flat embedding gives an embedding. -/
lemma isEmbedding_of_isLocallyFlatEmbedding {S X : Type*} [TopologicalSpace S]
    [TopologicalSpace X] {B : Set X} {f : S → X} (hf : IsLocallyFlatEmbedding B f) :
    IsEmbedding f :=
  (show IsEmbedding f ∧ _ from hf).1

/-- Local flatness is kept when the source is reparametrised by a homeomorphism. -/
lemma isLocallyFlatEmbedding_comp_homeomorph {S X : Type*} [TopologicalSpace S]
    [TopologicalSpace X] {B : Set X} {f : S → X} (hf : IsLocallyFlatEmbedding B f)
    (e : S ≃ₜ S) : IsLocallyFlatEmbedding B (f ∘ e) := by
  have hr : range (f ∘ e) = range f := e.surjective.range_comp f
  obtain ⟨hemb, hch⟩ := (show IsEmbedding f ∧ _ from hf)
  refine (show IsEmbedding (f ∘ e) ∧ ∀ p ∈ range (f ∘ e), _ from ⟨hemb.comp e.isEmbedding, ?_⟩)
  rw [hr]
  exact hch

/-- A homeomorphism `Φ` of `X` restricts to a homeomorphism from `Φ(U)` onto `U`, which carries
the points of a set `T'` to the points of `T` when `T'` is `Φ(T)`. -/
lemma image_restrict_symm {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (U T T' : Set X)
    (hT : ∀ x, x ∈ T' ↔ Φ.symm x ∈ T) :
    (Φ.symm.subtype (p := fun x => x ∈ Φ.symm ⁻¹' U) (q := fun y => y ∈ U)
      (fun _ => Iff.rfl)) '' {u : ↥(Φ.symm ⁻¹' U) | (u : X) ∈ T'} =
      {w : ↥U | (w : X) ∈ T} := by
  refine Set.ext fun w => ⟨fun ⟨u, hu, hw⟩ => ?_, fun hw => ?_⟩
  · rw [← hw]
    exact (hT u).1 hu
  · refine ⟨⟨Φ w, show Φ.symm (Φ w) ∈ U by simp⟩,
      (hT _).2 (by simpa using hw), ?_⟩
    apply Subtype.ext
    exact Φ.symm_apply_apply w

/-- The image under `Φ(U) ≃ₜ U` followed by a chart `h` of `U`. -/
lemma image_restrict_symm_trans {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (Φ : X ≃ₜ X) (U T T' : Set X) (hT : ∀ x, x ∈ T' ↔ Φ.symm x ∈ T) (h : U ≃ₜ Z) :
    ((Φ.symm.subtype (p := fun x => x ∈ Φ.symm ⁻¹' U) (q := fun y => y ∈ U)
      (fun _ => Iff.rfl)).trans h) '' {u : ↥(Φ.symm ⁻¹' U) | (u : X) ∈ T'} =
      h '' {w : ↥U | (w : X) ∈ T} := by
  rw [← image_restrict_symm Φ U T T' hT, ← Set.image_comp]
  rfl

/-- Local flatness is kept under a homeomorphism of the ambient space that keeps the boundary. -/
lemma isLocallyFlatEmbedding_homeomorph_comp {S X : Type*} [TopologicalSpace S]
    [TopologicalSpace X] {B : Set X} {f : S → X} (hf : IsLocallyFlatEmbedding B f)
    (Φ : X ≃ₜ X) (hB : ∀ x, Φ x ∈ B ↔ x ∈ B) : IsLocallyFlatEmbedding B (Φ ∘ f) := by
  obtain ⟨hemb, hch⟩ := (show IsEmbedding f ∧ ∀ p ∈ range f, _ from hf)
  have hr : ∀ x, x ∈ range (Φ ∘ f) ↔ Φ.symm x ∈ range f := by
    intro x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, by simp⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by simp [ht]⟩
  have hB' : ∀ x, x ∈ B ↔ Φ.symm x ∈ B := by
    intro x
    simpa using hB (Φ.symm x)
  refine (show IsEmbedding (Φ ∘ f) ∧ ∀ p ∈ range (Φ ∘ f), _ from
    ⟨Φ.isEmbedding.comp hemb, ?_⟩)
  rintro p ⟨s, rfl⟩
  obtain ⟨hoff, hon⟩ := hch (f s) ⟨s, rfl⟩
  have hsU : ∀ U : Set X, f s ∈ U → (Φ ∘ f) s ∈ Φ.symm ⁻¹' U := fun U h => by simpa using h
  constructor
  · intro hp
    obtain ⟨U, hU, hsu, h, hh⟩ := hoff (fun h => hp ((hB _).2 h))
    refine ⟨Φ.symm ⁻¹' U, hU.preimage Φ.symm.continuous, hsU U hsu,
      (Φ.symm.subtype (p := fun x => x ∈ Φ.symm ⁻¹' U) (q := fun y => y ∈ U)
        (fun _ => Iff.rfl)).trans h, ?_⟩
    rw [image_restrict_symm_trans Φ U _ _ hr h, hh]
  · intro hp
    obtain ⟨U, hU, hsu, h, hh, hhB⟩ := hon ((hB _).1 hp)
    refine ⟨Φ.symm ⁻¹' U, hU.preimage Φ.symm.continuous, hsU U hsu,
      (Φ.symm.subtype (p := fun x => x ∈ Φ.symm ⁻¹' U) (q := fun y => y ∈ U)
        (fun _ => Iff.rfl)).trans h, ?_, ?_⟩
    · rw [image_restrict_symm_trans Φ U _ _ hr h, hh]
    · rw [image_restrict_symm_trans Φ U _ _ hB' h, hhB]

/-- A concordance meets `S³ × {0, 1}` at its two ends only, and is an embedding: the clause
that the cylinders are properly embedded, and the embedding half of local flatness. -/
theorem T7r : ∀ {m : ℕ} {K L : Fin m × Circle → 𝕊³}, Knot.TopologicallyConcordant K L →
    ∃ c : Fin m × Circle × unitInterval → 𝕊³ × unitInterval,
      (∀ i z, c (i, z, 0) = (K (i, z), 0)) ∧ (∀ i z, c (i, z, 1) = (L (i, z), 1)) ∧
      Topology.IsEmbedding c ∧ (∀ p, ((c p).2 = 0 ∨ (c p).2 = 1) → (p.2.2 = 0 ∨ p.2.2 = 1)) := by
  rintro m K L ⟨c, h0, h1, hp, hc⟩
  exact ⟨c, h0, h1, isEmbedding_of_isLocallyFlatEmbedding hc, hp⟩

/-- The two empty links (`m = 0`) are concordant. -/
theorem T1 : ∀ K L : Fin 0 × Circle → 𝕊³, Knot.TopologicallyConcordant K L := by
  intro K L
  refine ⟨fun p => p.1.elim0, fun i => i.elim0, fun i => i.elim0, fun p => p.1.elim0, ?_⟩
  refine (show IsEmbedding _ ∧ ∀ p ∈ range _, _ from ⟨IsEmbedding.of_subsingleton _, ?_⟩)
  rintro _ ⟨p, -⟩
  exact p.1.elim0

/-- When the product cylinder `K × [0, 1]` is a locally flat embedding relative to
`S³ × {0, 1}`, the link `K` is concordant to itself. -/
theorem T4p : ∀ {m : ℕ} (K : Fin m × Circle → 𝕊³),
    IsLocallyFlatEmbedding {x : 𝕊³ × unitInterval | x.2 = 0 ∨ x.2 = 1}
      (fun p : Fin m × Circle × unitInterval => (K (p.1, p.2.1), p.2.2)) →
    Knot.TopologicallyConcordant K K := by
  intro m K h
  exact ⟨_, fun _ _ => rfl, fun _ _ => rfl, fun _ hp => hp, h⟩

/-- The great circle `γ z = (Re z, Im z, 0, 0)`, the round unknot as a one-component link,
is topologically concordant to itself, by the product cylinder `γ × [0, 1]`, which is a locally
flat embedding relative to `S³ × {0, 1}` (charts by stereographic projection from the two poles
`± e₀` of the circle): a concordance of knots with no hypothesis left. -/
theorem T4γ : Knot.TopologicallyConcordant GreatCircleCylinder.γ GreatCircleCylinder.γ :=
  ⟨GreatCircleCylinder.cyl, fun _ _ => rfl, fun _ _ => rfl, fun _ hp => hp,
    GreatCircleCylinder.isLocallyFlatEmbedding_cyl⟩

/-- The two ends of a concordance are embeddings. -/
theorem T6a : ∀ {m : ℕ} {K L : Fin m × Circle → 𝕊³}, Knot.TopologicallyConcordant K L →
    Topology.IsEmbedding K ∧ Topology.IsEmbedding L := by
  rintro m K L ⟨c, h0, h1, -, hc⟩
  have key : ∀ (t : unitInterval) (M : Fin m × Circle → 𝕊³),
      (∀ i z, c (i, z, t) = (M (i, z), t)) → IsEmbedding M := by
    intro t M hM
    have hι : IsEmbedding (fun x : Fin m × Circle => (x.1, x.2, t)) :=
      (Homeomorph.prodAssoc (Fin m) Circle unitInterval).isEmbedding.comp
        (isEmbedding_prodMkLeft t)
    have heq : (fun y : 𝕊³ => (y, t)) ∘ M = c ∘ (fun x : Fin m × Circle => (x.1, x.2, t)) := by
      funext x
      exact (hM x.1 x.2).symm
    rw [← (isEmbedding_prodMkLeft t).of_comp_iff, heq]
    exact (isEmbedding_of_isLocallyFlatEmbedding hc).comp hι
  exact ⟨key 0 K h0, key 1 L h1⟩

/-- A non-injective link in the first slot is concordant to nothing. -/
theorem T5a : ∀ {m : ℕ} (K L : Fin m × Circle → 𝕊³), ¬ Function.Injective K →
    ¬ Knot.TopologicallyConcordant K L :=
  fun _ _ hK h => hK (T6a h).1.injective

/-- A non-injective link in the second slot is concordant to nothing. -/
theorem T5b : ∀ {m : ℕ} (K L : Fin m × Circle → 𝕊³), ¬ Function.Injective L →
    ¬ Knot.TopologicallyConcordant K L :=
  fun _ _ hL h => hL (T6a h).2.injective

/-- The point `-1 = exp (iπ)` and the point `1` of the circle are distinct, so a map that agrees
on them is not injective. -/
lemma not_injective_of_eq {m : ℕ} {M : Fin (m + 1) × Circle → 𝕊³}
    (h : M (0, Circle.exp Real.pi) = M (0, 1)) : ¬ Function.Injective M :=
  fun hM => Circle.exp_pi_ne_one (congrArg Prod.snd (hM h))

/-- The constant loop at `m = 1` is concordant to nothing, in either slot. -/
theorem T5c : ∀ (x : 𝕊³) (L : Fin 1 × Circle → 𝕊³),
    ¬ Knot.TopologicallyConcordant (fun _ => x) L ∧ ¬ Knot.TopologicallyConcordant L (fun _ => x) :=
  fun _ L => ⟨T5a _ L (not_injective_of_eq rfl), T5b L _ (not_injective_of_eq rfl)⟩

/-- The doubled loop `δ` is not injective: `δ (-1) = δ 1`. -/
lemma δ_not_injective : ¬ Function.Injective δ := by
  refine not_injective_of_eq ?_
  have h : Circle.exp Real.pi ^ 2 = (1 : Circle) ^ 2 := by
    rw [pow_two, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi, one_pow]
  exact congrArg GreatCircleCylinder.γpt h

/-- The doubled loop is concordant to nothing, in either slot. -/
theorem T5d : ∀ L : Fin 1 × Circle → 𝕊³,
    ¬ Knot.TopologicallyConcordant δ L ∧ ¬ Knot.TopologicallyConcordant L δ :=
  fun L => ⟨T5a δ L δ_not_injective, T5b L δ δ_not_injective⟩

/-- Reparametrising both ends alike by a homeomorphism of the circle keeps concordance. -/
theorem T8i : ∀ {m : ℕ} {K L : Fin m × Circle → 𝕊³} (φ : Circle ≃ₜ Circle),
    Knot.TopologicallyConcordant K L →
    Knot.TopologicallyConcordant (fun p => K (p.1, φ p.2)) (fun p => L (p.1, φ p.2)) := by
  rintro m K L φ ⟨c, h0, h1, hp, hc⟩
  let e : Fin m × Circle × unitInterval ≃ₜ Fin m × Circle × unitInterval :=
    (Homeomorph.refl _).prodCongr (φ.prodCongr (Homeomorph.refl _))
  exact ⟨c ∘ e, fun i z => h0 i (φ z), fun i z => h1 i (φ z), fun q hq => hp (e q) hq,
    isLocallyFlatEmbedding_comp_homeomorph hc e⟩

/-- The homeomorphism of the `m` cylinders that turns the circle of the `i`-th cylinder at height
`t` by the angle `t * θ i`. -/
noncomputable def twist {m : ℕ} (θ : Fin m → ℝ) :
    Fin m × Circle × unitInterval ≃ₜ Fin m × Circle × unitInterval where
  toFun p := (p.1, Circle.exp ((p.2.2 : ℝ) * θ p.1) * p.2.1, p.2.2)
  invFun p := (p.1, Circle.exp (-((p.2.2 : ℝ) * θ p.1)) * p.2.1, p.2.2)
  left_inv p := by
    simp only [← mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, one_mul]
  right_inv p := by
    simp only [← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
  continuous_toFun := by
    have hθ : Continuous fun p : Fin m × Circle × unitInterval => θ p.1 :=
      (continuous_of_discreteTopology (f := θ)).comp continuous_fst
    fun_prop
  continuous_invFun := by
    have hθ : Continuous fun p : Fin m × Circle × unitInterval => θ p.1 :=
      (continuous_of_discreteTopology (f := θ)).comp continuous_fst
    fun_prop

/-- One end of a concordance may be rotated.  If `K` is concordant to `L`, then `K` is
concordant to `L` with its `i`-th component reparametrised by the rotation by the angle `θ i`:
concordance is a relation of oriented links, not of parametrised maps. -/
theorem T8r : ∀ {m : ℕ} {K L : Fin m × Circle → 𝕊³} (θ : Fin m → ℝ),
    Knot.TopologicallyConcordant K L →
    Knot.TopologicallyConcordant K (fun p => L (p.1, Circle.exp (θ p.1) * p.2)) := by
  rintro m K L θ ⟨c, h0, h1, hp, hc⟩
  refine ⟨c ∘ twist θ, fun i z => ?_, fun i z => ?_, fun q hq => hp (twist θ q) hq,
    isLocallyFlatEmbedding_comp_homeomorph hc (twist θ)⟩
  · have h : twist θ (i, z, 0) = (i, z, 0) := by
      simp [twist]
    rw [Function.comp_apply, h, h0]
  · have h : twist θ (i, z, 1) = (i, Circle.exp (θ i) * z, 1) := by
      simp [twist]
    rw [Function.comp_apply, h, h1]

/-- The great circle `γ` is concordant to `γ` turned by a half turn, `z ↦ γ (-z)`: a
concordance between two different maps with the same oriented image. -/
theorem T4r : Knot.TopologicallyConcordant GreatCircleCylinder.γ
      (fun p => GreatCircleCylinder.γ (p.1, Circle.exp Real.pi * p.2)) ∧
    GreatCircleCylinder.γ ≠ fun p => GreatCircleCylinder.γ (p.1, Circle.exp Real.pi * p.2) := by
  refine ⟨T8r (fun _ => Real.pi) T4γ, fun h => ?_⟩
  have h1 : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    simp
  have h2 := congrFun h (0, 1)
  rw [h1, mul_one] at h2
  exact GreatCircleCylinder.γ_nondegenerate.2 h2

/-- One end of a concordance may be reparametrised, component by component, by any
orientation-preserving homeomorphism of the circle. Such a homeomorphism is `e^{ix} ↦ e^{i f x}`
for a continuous, strictly increasing `f : ℝ → ℝ` with `f (x + 2π) = f x + 2π`, written here as
`z ↦ exp (f (arg z))`. The cylinders are reparametrised at height `t` by the lift
`(1 - t) x + t f x`. So concordance is a relation of oriented links, not of parametrised maps. -/
theorem T8φ : ∀ {m : ℕ} {K L : Fin m × Circle → 𝕊³} (f : Fin m → ℝ → ℝ),
    (∀ i, Continuous (f i)) → (∀ i, StrictMono (f i)) →
    (∀ i x, f i (x + 2 * Real.pi) = f i x + 2 * Real.pi) →
    Knot.TopologicallyConcordant K L →
    Knot.TopologicallyConcordant K
      (fun p => L (p.1, Circle.exp (f p.1 (Complex.arg (p.2 : ℂ))))) := by
  rintro m K L f hc hm hp ⟨c, h0, h1, hq, hflat⟩
  refine ⟨c ∘ CircleReparam.isotopy f hc hm hp, fun i z => ?_, fun i z => ?_, fun q hq' => ?_,
    isLocallyFlatEmbedding_comp_homeomorph hflat (CircleReparam.isotopy f hc hm hp)⟩
  · rw [Function.comp_apply, CircleReparam.isotopy_zero, h0]
  · rw [Function.comp_apply, CircleReparam.isotopy_one, h1]
  · obtain ⟨i, z, t⟩ := q
    have h := hq _ hq'
    rwa [CircleReparam.isotopy_apply] at h

/-- The lift `x ↦ x + sin x / 2` is strictly increasing. -/
lemma strictMono_add_sin_div_two : StrictMono fun x : ℝ => x + Real.sin x / 2 := by
  refine strictMono_of_deriv_pos fun x => ?_
  have h : deriv (fun x : ℝ => x + Real.sin x / 2) x = 1 + Real.cos x / 2 := by
    have h1 : HasDerivAt (fun x : ℝ => x + Real.sin x / 2) (1 + Real.cos x / 2) x :=
      (hasDerivAt_id x).add ((Real.hasDerivAt_sin x).div_const 2)
    exact h1.deriv
  rw [h]
  have := Real.neg_one_le_cos x
  linarith

/-- The great circle `γ` is concordant to its reparametrisation by
`e^{ix} ↦ e^{i (x + sin x / 2)}`, which is not a rotation; the two maps differ at `z = i`. -/
theorem T4φ : Knot.TopologicallyConcordant GreatCircleCylinder.γ
      (fun p => GreatCircleCylinder.γ (p.1, Circle.exp (Complex.arg (p.2 : ℂ) +
        Real.sin (Complex.arg (p.2 : ℂ)) / 2))) ∧
    GreatCircleCylinder.γ ≠ fun p => GreatCircleCylinder.γ (p.1,
      Circle.exp (Complex.arg (p.2 : ℂ) + Real.sin (Complex.arg (p.2 : ℂ)) / 2)) := by
  refine ⟨T8φ (fun _ x => x + Real.sin x / 2) (fun _ => by fun_prop)
    (fun _ => strictMono_add_sin_div_two)
    (fun _ x => by rw [Real.sin_add_two_pi]; ring) T4γ, fun h => ?_⟩
  have h2 := congrFun h (0, Circle.exp (Real.pi / 2))
  have harg : Complex.arg ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Real.pi / 2 :=
    Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simp only [GreatCircleCylinder.γ] at h2
  rw [harg, Real.sin_pi_div_two] at h2
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (GreatCircleCylinder.γpt_injective h2)
  have h3 : (k : ℝ) * (2 * Real.pi) = -(1 / 2) := by linarith
  have hpi := Real.two_le_pi
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have h4 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    nlinarith
  · rw [hk0] at h3
    norm_num at h3
  · have h4 : (0 : ℝ) < k := by exact_mod_cast hk0
    nlinarith

/-- Concordance is symmetric, by `t ↦ 1 - t` on the cylinders and on `S³ × [0, 1]`. -/
theorem T9 : ∀ {m : ℕ} {K L : Fin m × Circle → 𝕊³}, Knot.TopologicallyConcordant K L →
    Knot.TopologicallyConcordant L K := by
  rintro m K L ⟨c, h0, h1, hp, hc⟩
  let e : Fin m × Circle × unitInterval ≃ₜ Fin m × Circle × unitInterval :=
    (Homeomorph.refl _).prodCongr ((Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph)
  let Φ : 𝕊³ × unitInterval ≃ₜ 𝕊³ × unitInterval :=
    (Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph
  have hB : ∀ x, Φ x ∈ {x : 𝕊³ × unitInterval | x.2 = 0 ∨ x.2 = 1} ↔
      x ∈ {x : 𝕊³ × unitInterval | x.2 = 0 ∨ x.2 = 1} := by
    intro x
    change unitInterval.symm x.2 = 0 ∨ unitInterval.symm x.2 = 1 ↔ x.2 = 0 ∨ x.2 = 1
    rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]
  refine ⟨Φ ∘ c ∘ e, fun i z => ?_, fun i z => ?_, fun q hq => ?_,
    isLocallyFlatEmbedding_homeomorph_comp (isLocallyFlatEmbedding_comp_homeomorph hc e) Φ hB⟩
  · change Φ (c (i, z, unitInterval.symm 0)) = _
    rw [unitInterval.symm_zero, h1]
    exact Prod.ext rfl unitInterval.symm_one
  · change Φ (c (i, z, unitInterval.symm 1)) = _
    rw [unitInterval.symm_one, h0]
    exact Prod.ext rfl unitInterval.symm_zero
  · change unitInterval.symm (c (e q)).2 = 0 ∨ unitInterval.symm (c (e q)).2 = 1 at hq
    rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm] at hq
    have h := hp (e q) hq
    change unitInterval.symm q.2.2 = 0 ∨ unitInterval.symm q.2.2 = 1 at h
    rwa [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm] at h

/-- The edge `v₃ = 0` of the closed half-space of `ℝ⁴` is connected. -/
lemma isPreconnected_edge :
    IsPreconnected {v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} | v.1 3 = 0} := by
  have hconv : IsPreconnected {v : EuclideanSpace ℝ (Fin 4) | v 3 = 0} := by
    refine Convex.isPreconnected ?_
    intro a ha b hb s t _ _ _
    show (s • a + t • b) 3 = 0
    simp [show a 3 = 0 from ha, show b 3 = 0 from hb]
  have h : (Subtype.val '' {v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} | v.1 3 = 0}) =
      {v : EuclideanSpace ℝ (Fin 4) | v 3 = 0} := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hv
      exact ⟨⟨v, ge_of_eq hv⟩, hv, rfl⟩
  have h3 : IsPreconnected
      (Subtype.val '' {v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} | v.1 3 = 0}) := by
    rw [h]
    exact hconv
  exact (Topology.IsInducing.subtypeVal
    (t := {v : EuclideanSpace ℝ (Fin 4) | 0 ≤ v 3})).isPreconnected_image.1 h3

/-- The near end of a concordance is a locally flat link in `S³`. Every point of `K` has an
open neighbourhood `V` in `S³` with a homeomorphism from `V` onto the hyperplane `v₃ = 0` of
`ℝ⁴`, a copy of `ℝ³`, that carries `K ∩ V` onto the line `v₁ = v₂ = v₃ = 0`. The chart is the
boundary part of a half-space chart of the cylinders: this uses the local flatness at the
boundary, and the clause that the cylinders meet `S³ × {0, 1}` only at their ends. -/
theorem T6b : ∀ {m : ℕ} {K L : Fin m × Circle → 𝕊³}, Knot.TopologicallyConcordant K L →
    ∀ x ∈ range K, ∃ V : Set 𝕊³, IsOpen V ∧ x ∈ V ∧
      ∃ g : V ≃ₜ {v : EuclideanSpace ℝ (Fin 4) // v 3 = 0},
        g '' {u | (u : 𝕊³) ∈ range K} = {v | v.1 1 = 0 ∧ v.1 2 = 0} := by
  rintro m K L ⟨c, h0, h1, hp, hc⟩ x ⟨⟨i, z⟩, rfl⟩
  obtain ⟨-, hch⟩ := (show IsEmbedding c ∧ ∀ p ∈ range c, _ from hc)
  obtain ⟨U, hU, hpU, h, hrange, hB⟩ :=
    (hch (K (i, z), 0) ⟨(i, z, 0), h0 i z⟩).2 (Or.inl rfl)
  have hmem : ∀ w : U, ((w : 𝕊³ × unitInterval).2 = 0 ∨ (w : 𝕊³ × unitInterval).2 = 1) →
      (h w).1 3 = 0 := by
    intro w hw
    have h2 : h w ∈ {v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} | v.1 3 = 0} := by
      rw [← hB]
      exact ⟨w, hw, rfl⟩
    exact h2
  have hval : ∀ v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3}, v.1 3 = 0 →
      ((h.symm v : U) : 𝕊³ × unitInterval).2 = 0 ∨
        ((h.symm v : U) : 𝕊³ × unitInterval).2 = 1 := by
    intro v hv
    have h2 : v ∈ {v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} | v.1 3 = 0} := hv
    rw [← hB] at h2
    obtain ⟨w, hw, rfl⟩ := h2
    rw [h.symm_apply_apply]
    exact hw
  have hS : ∀ v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3}, v.1 3 = 0 →
      ((h.symm v : U) : 𝕊³ × unitInterval).2 = 0 := by
    intro v hv
    rcases hval v hv with e | e
    · exact e
    · exfalso
      have hpre : IsPreconnected (h.symm '' {v | v.1 3 = 0}) :=
        isPreconnected_edge.image _ h.symm.continuous.continuousOn
      have hτ : Continuous fun w : U => ((w : 𝕊³ × unitInterval).2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      have ha : (⟨(K (i, z), 0), hpU⟩ : U) ∈ h.symm '' {v | v.1 3 = 0} :=
        ⟨h ⟨(K (i, z), 0), hpU⟩, hmem _ (Or.inl rfl), h.symm_apply_apply _⟩
      have hb : h.symm v ∈ h.symm '' {v | v.1 3 = 0} := ⟨v, hv, rfl⟩
      have hiv := hpre.intermediate_value ha hb hτ.continuousOn
      have h12 : (1 / 2 : ℝ) ∈ Set.Icc
          (((⟨(K (i, z), 0), hpU⟩ : U) : 𝕊³ × unitInterval).2 : ℝ)
          (((h.symm v : U) : 𝕊³ × unitInterval).2 : ℝ) := by
        rw [e]
        constructor <;> norm_num
      obtain ⟨w, ⟨v', hv', rfl⟩, hw⟩ := hiv h12
      have hw' : (((h.symm v' : U) : 𝕊³ × unitInterval).2 : ℝ) = 1 / 2 := hw
      rcases hval v' hv' with e' | e' <;> rw [e'] at hw' <;> norm_num at hw'
  let V : Set 𝕊³ := (fun y : 𝕊³ => (y, (0 : unitInterval))) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.prodMk continuous_const)
  have hfwd : ∀ y : V, (h ⟨((y : 𝕊³), 0), y.2⟩).1 3 = 0 := fun y => hmem _ (Or.inl rfl)
  have hback : ∀ v : {v : EuclideanSpace ℝ (Fin 4) // v 3 = 0},
      (((h.symm ⟨v.1, ge_of_eq v.2⟩ : U) : 𝕊³ × unitInterval).1, (0 : unitInterval)) =
        ((h.symm ⟨v.1, ge_of_eq v.2⟩ : U) : 𝕊³ × unitInterval) := fun v =>
    Prod.ext rfl (hS ⟨v.1, ge_of_eq v.2⟩ v.2).symm
  have hinV : ∀ v : {v : EuclideanSpace ℝ (Fin 4) // v 3 = 0},
      ((h.symm ⟨v.1, ge_of_eq v.2⟩ : U) : 𝕊³ × unitInterval).1 ∈ V := by
    intro v
    show (((h.symm ⟨v.1, ge_of_eq v.2⟩ : U) : 𝕊³ × unitInterval).1, (0 : unitInterval)) ∈ U
    rw [hback v]
    exact (h.symm ⟨v.1, ge_of_eq v.2⟩).2
  let g : V ≃ₜ {v : EuclideanSpace ℝ (Fin 4) // v 3 = 0} :=
    { toFun := fun y => ⟨(h ⟨((y : 𝕊³), 0), y.2⟩).1, hfwd y⟩
      invFun := fun v => ⟨((h.symm ⟨v.1, ge_of_eq v.2⟩ : U) : 𝕊³ × unitInterval).1, hinV v⟩
      left_inv := fun y => by
        apply Subtype.ext
        show ((h.symm (h ⟨((y : 𝕊³), 0), y.2⟩) : U) : 𝕊³ × unitInterval).1 = y
        rw [h.symm_apply_apply]
      right_inv := fun v => by
        apply Subtype.ext
        have e : (⟨(((h.symm ⟨v.1, ge_of_eq v.2⟩ : U) : 𝕊³ × unitInterval).1, 0), hinV v⟩ : U) =
            h.symm ⟨v.1, ge_of_eq v.2⟩ :=
          Subtype.ext (hback v)
        show (h ⟨(((h.symm ⟨v.1, ge_of_eq v.2⟩ : U) : 𝕊³ × unitInterval).1, 0), hinV v⟩).1 = v.1
        rw [e, h.apply_symm_apply]
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp (h.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const)
          fun y : V => y.2))) hfwd
      continuous_invFun := Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp
        (h.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun v => ge_of_eq v.2 :
            ∀ v : {v : EuclideanSpace ℝ (Fin 4) // v 3 = 0}, 0 ≤ v.1 3))))) hinV }
  refine ⟨V, hV, hpU, g, ?_⟩
  ext v
  constructor
  · rintro ⟨y, ⟨⟨i', z'⟩, hy⟩, rfl⟩
    have h2 : h ⟨((y : 𝕊³), 0), y.2⟩ ∈
        {v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} | v.1 1 = 0 ∧ v.1 2 = 0} := by
      rw [← hrange]
      exact ⟨_, ⟨(i', z', 0), by rw [h0, hy]⟩, rfl⟩
    exact h2
  · intro hv
    have h2 : (⟨v.1, ge_of_eq v.2⟩ : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3}) ∈
        {v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} | v.1 1 = 0 ∧ v.1 2 = 0} := hv
    rw [← hrange] at h2
    obtain ⟨w, ⟨⟨i', z', t'⟩, hw⟩, hw'⟩ := h2
    have hw2 : w = h.symm ⟨v.1, ge_of_eq v.2⟩ := by rw [← hw', h.symm_apply_apply]
    have ht0 : (w : 𝕊³ × unitInterval).2 = 0 := by
      rw [hw2]
      exact hS ⟨v.1, ge_of_eq v.2⟩ v.2
    have ht' : t' = 0 := by
      rcases hp (i', z', t') (Or.inl (by rw [hw]; exact ht0)) with e | e
      · exact e
      · exfalso
        have e' : t' = 1 := e
        rw [e', h1] at hw
        have h3 := congrArg Prod.snd hw
        rw [ht0] at h3
        exact one_ne_zero h3
    refine ⟨g.symm v, ⟨(i', z'), ?_⟩, g.apply_symm_apply v⟩
    show K (i', z') = ((h.symm ⟨v.1, ge_of_eq v.2⟩ : U) : 𝕊³ × unitInterval).1
    rw [← hw2, ← hw, ht', h0]

/-- the far end of a concordance is a locally flat link in `S³` as well, by symmetry. -/
theorem T6c : ∀ {m : ℕ} {K L : Fin m × Circle → 𝕊³}, Knot.TopologicallyConcordant K L →
    ∀ x ∈ range L, ∃ V : Set 𝕊³, IsOpen V ∧ x ∈ V ∧
      ∃ g : V ≃ₜ {v : EuclideanSpace ℝ (Fin 4) // v 3 = 0},
        g '' {u | (u : 𝕊³) ∈ range L} = {v | v.1 1 = 0 ∧ v.1 2 = 0} :=
  fun h => T6b (T9 h)

end Knot.TopologicalConcordanceSanity

namespace Knot.TopologicalConcordanceSanity

open Set Topology

/-- Concordance is invariant under the homeomorphisms of `S³`: if `K` is concordant to `L`,
then `Ψ ∘ K` is concordant to `Ψ ∘ L`, by the cylinders carried along by `Ψ × id`. -/
theorem T8Ψ : ∀ {m : ℕ} {K L : Fin m × Circle → 𝕊³} (Ψ : 𝕊³ ≃ₜ 𝕊³),
    Knot.TopologicallyConcordant K L → Knot.TopologicallyConcordant (Ψ ∘ K) (Ψ ∘ L) := by
  rintro m K L Ψ ⟨c, h0, h1, hp, hc⟩
  refine ⟨Ψ.prodCongr (Homeomorph.refl unitInterval) ∘ c, fun i z => ?_, fun i z => ?_,
    fun q hq => hp q hq,
    isLocallyFlatEmbedding_homeomorph_comp hc (Ψ.prodCongr (Homeomorph.refl unitInterval))
      fun x => Iff.rfl⟩
  · rw [Function.comp_apply, h0]
    rfl
  · rw [Function.comp_apply, h1]
    rfl

/-- Every image of the great circle under a homeomorphism of `S³` is concordant to itself. -/
theorem T4Ψ : ∀ Ψ : 𝕊³ ≃ₜ 𝕊³,
    Knot.TopologicallyConcordant (Ψ ∘ GreatCircleCylinder.γ) (Ψ ∘ GreatCircleCylinder.γ) :=
  fun Ψ => T8Ψ Ψ T4γ

open Classical in
/-- The great circle with its values at `1` and `-1` exchanged: a bijection of the circle onto the
great circle that is not continuous. -/
noncomputable def γswap : Fin 1 × Circle → 𝕊³ :=
  fun p => GreatCircleCylinder.γpt (Equiv.swap (1 : Circle) (-1) p.2)

open Classical in
/-- `γswap` is injective. -/
lemma γswap_injective : Function.Injective γswap := by
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  exact Prod.ext (Subsingleton.elim _ _)
    ((Equiv.swap (1 : Circle) (-1)).injective (GreatCircleCylinder.γpt_injective h))

open Classical in
/-- `γswap` is not continuous: along `exp (1 / (n + 1)) → 1` its values tend to `γ 1`, not to its
value `γ (-1)` at `1`. -/
lemma γswap_not_continuous : ¬ Continuous γswap := by
  intro hc
  have hpi : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    simp
  have hu : Filter.Tendsto (fun n : ℕ => Circle.exp (1 / ((n : ℝ) + 1))) Filter.atTop
      (𝓝 (1 : Circle)) := by
    have h := (Circle.exp.continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Circle.exp_zero] at h
  have hmem : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) Real.pi ∧ 0 < 1 / ((n : ℝ) + 1) ∧
      1 / ((n : ℝ) + 1) ≤ 1 := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one h1]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨⟨h3.le, h2.trans (by linarith [Real.two_le_pi])⟩, h3, h2⟩
  have hinj := Circle.exp_injOn_Icc (a := 0) (b := Real.pi) (by linarith [Real.pi_pos])
  have hne : ∀ n : ℕ, Circle.exp (1 / ((n : ℝ) + 1)) ≠ 1 ∧
      Circle.exp (1 / ((n : ℝ) + 1)) ≠ -1 := by
    intro n
    obtain ⟨hm, hpos, hle⟩ := hmem n
    constructor
    · intro h
      have := hinj hm ⟨le_rfl, Real.pi_pos.le⟩ (h.trans Circle.exp_zero.symm)
      linarith
    · intro h
      have := hinj hm ⟨Real.pi_pos.le, le_rfl⟩ (h.trans hpi.symm)
      linarith [Real.two_le_pi]
  have h1 : Filter.Tendsto (fun n : ℕ => γswap (0, Circle.exp (1 / ((n : ℝ) + 1)))) Filter.atTop
      (𝓝 (γswap (0, 1))) :=
    (hc.tendsto (0, 1)).comp (tendsto_const_nhds.prodMk_nhds hu)
  have h2 : Filter.Tendsto (fun n : ℕ => γswap (0, Circle.exp (1 / ((n : ℝ) + 1)))) Filter.atTop
      (𝓝 (GreatCircleCylinder.γpt 1)) := by
    have e : (fun n : ℕ => γswap (0, Circle.exp (1 / ((n : ℝ) + 1)))) =
        fun n : ℕ => GreatCircleCylinder.γpt (Circle.exp (1 / ((n : ℝ) + 1))) :=
      funext fun n => by
        show GreatCircleCylinder.γpt (Equiv.swap (1 : Circle) (-1) _) = _
        rw [Equiv.swap_apply_of_ne_of_ne (hne n).1 (hne n).2]
    rw [e]
    exact (GreatCircleCylinder.continuous_γpt.tendsto 1).comp hu
  have h3 : γswap (0, 1) = GreatCircleCylinder.γpt (-1) := by
    show GreatCircleCylinder.γpt (Equiv.swap (1 : Circle) (-1) 1) = _
    rw [Equiv.swap_apply_left]
  have h4 := GreatCircleCylinder.γpt_injective ((h3.symm.trans (tendsto_nhds_unique h1 h2)))
  exact Circle.exp_pi_ne_one (hpi.trans h4)

/-- An injective map that is not continuous is concordant to nothing, in either slot: the
great circle with two of its values exchanged. -/
theorem T5e : Function.Injective γswap ∧ ∀ L : Fin 1 × Circle → 𝕊³,
    ¬ Knot.TopologicallyConcordant γswap L ∧ ¬ Knot.TopologicallyConcordant L γswap :=
  ⟨γswap_injective, fun _ => ⟨fun h => γswap_not_continuous (T6a h).1.continuous,
    fun h => γswap_not_continuous (T6a h).2.continuous⟩⟩

end Knot.TopologicalConcordanceSanity

namespace Knot.TopologicalConcordanceSanity

open Set Topology

/-- Every locally flat link is concordant to itself. If `K` is an embedding and every point
of its image has an open neighbourhood `V` in `S³` with a homeomorphism of `V` onto the hyperplane
`v₃ = 0` of `ℝ⁴` that carries `K ∩ V` onto the line `v₁ = v₂ = v₃ = 0`, then the product cylinder
`K × [0, 1]` is a concordance from `K` to `K`: its charts are the products of the charts of `K`
with charts of the interval. -/
theorem T4f : ∀ {m : ℕ} (K : Fin m × Circle → 𝕊³), Topology.IsEmbedding K →
    (∀ x ∈ range K, ∃ V : Set 𝕊³, IsOpen V ∧ x ∈ V ∧
      ∃ g : V ≃ₜ {v : EuclideanSpace ℝ (Fin 4) // v 3 = 0},
        g '' {u | (u : 𝕊³) ∈ range K} = {v | v.1 1 = 0 ∧ v.1 2 = 0}) →
    Knot.TopologicallyConcordant K K := by
  intro m K hK hflat
  refine ⟨fun p => (K (p.1, p.2.1), p.2.2), fun _ _ => rfl, fun _ _ => rfl, fun _ hp => hp, ?_⟩
  refine ProductCylinder.isLocallyFlatEmbedding_of_range (A := range K) ?_ ?_ hflat
  · exact (hK.prodMap IsEmbedding.id).comp
      (Homeomorph.prodAssoc (Fin m) Circle unitInterval).symm.isEmbedding
  · ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p.1, p.2.1), rfl⟩
    · rintro ⟨⟨i, z⟩, h⟩
      exact ⟨(i, z, q.2), Prod.ext h rfl⟩

/-- The links concordant to themselves are exactly the locally flat links: the embeddings
of `m` circles in `S³` whose image is, near each of its points, a line in a chart of `S³`. -/
theorem T4iff : ∀ {m : ℕ} (K : Fin m × Circle → 𝕊³), Knot.TopologicallyConcordant K K ↔
    (Topology.IsEmbedding K ∧ ∀ x ∈ range K, ∃ V : Set 𝕊³, IsOpen V ∧ x ∈ V ∧
      ∃ g : V ≃ₜ {v : EuclideanSpace ℝ (Fin 4) // v 3 = 0},
        g '' {u | (u : 𝕊³) ∈ range K} = {v | v.1 1 = 0 ∧ v.1 2 = 0}) :=
  fun K => ⟨fun h => ⟨(T6a h).1, T6b h⟩, fun h => T4f K h.1 h.2⟩

/-- Both ends of a concordance are concordant to themselves: the relation is reflexive on
the links that it relates to anything. -/
theorem T4s : ∀ {m : ℕ} {K L : Fin m × Circle → 𝕊³}, Knot.TopologicallyConcordant K L →
    Knot.TopologicallyConcordant K K ∧ Knot.TopologicallyConcordant L L :=
  fun h => ⟨T4f _ (T6a h).1 (T6b h), T4f _ (T6a h).2 (T6c h)⟩

end Knot.TopologicalConcordanceSanity

namespace Knot.TopologicalConcordanceSanity

open Set Topology GreatCircleCylinder

/-- T10: isotopic links are concordant. Let `Φ` be a homeomorphism of `S³ × [0, 1]` that keeps
every level, is the identity at level `0` and is `Ψ` at level `1` (an ambient isotopy from the
identity to `Ψ`). If `K` is concordant to `L`, then `K` is concordant to `Ψ ∘ L`, by the
cylinders carried along by `Φ`. -/
theorem T10 : ∀ {m : ℕ} {K L : Fin m × Circle → 𝕊³}
    (Φ : 𝕊³ × unitInterval ≃ₜ 𝕊³ × unitInterval) (Ψ : 𝕊³ → 𝕊³),
    (∀ q, (Φ q).2 = q.2) → (∀ x, Φ (x, 0) = (x, 0)) → (∀ x, Φ (x, 1) = (Ψ x, 1)) →
    Knot.TopologicallyConcordant K L → Knot.TopologicallyConcordant K (Ψ ∘ L) := by
  rintro m K L Φ Ψ hlev hΦ0 hΦ1 ⟨c, h0, h1, hp, hc⟩
  refine ⟨Φ ∘ c, fun i z => ?_, fun i z => ?_, fun q hq => hp q ?_,
    isLocallyFlatEmbedding_homeomorph_comp hc Φ fun x => ?_⟩
  · rw [Function.comp_apply, h0, hΦ0]
  · rw [Function.comp_apply, h1, hΦ1]
    rfl
  · rwa [Function.comp_apply, hlev] at hq
  · show (Φ x).2 = 0 ∨ (Φ x).2 = 1 ↔ x.2 = 0 ∨ x.2 = 1
    rw [hlev]

/-- The coordinates of the point `(a, b, c, d)` of `S³`. -/
lemma co_mk4 (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) (i : Fin 4) :
    co (mk4 a b c d h) i = ![a, b, c, d] i :=
  rfl

/-- Two points of `S³` with the same coordinates are equal. -/
lemma ext_co {x y : 𝕊³} (h : ∀ i, co x i = co y i) : x = y :=
  Subtype.ext (PiLp.ext h)

/-- The rotation of `S³` by the angle `a` in the plane of the coordinates `1` and `2`. -/
noncomputable def rot (a : ℝ) (x : 𝕊³) : 𝕊³ :=
  mk4 (co x 0) (Real.cos a * co x 1 - Real.sin a * co x 2)
    (Real.sin a * co x 1 + Real.cos a * co x 2) (co x 3) (by
      nlinarith [co_sq x, Real.sin_sq_add_cos_sq a])

/-- Rotating back. -/
lemma rot_neg_rot (a : ℝ) (x : 𝕊³) : rot (-a) (rot a x) = x := by
  refine ext_co fun i => ?_
  fin_cases i
  · rfl
  · show Real.cos (-a) * (Real.cos a * co x 1 - Real.sin a * co x 2) -
      Real.sin (-a) * (Real.sin a * co x 1 + Real.cos a * co x 2) = co x 1
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination (co x 1) * Real.sin_sq_add_cos_sq a
  · show Real.sin (-a) * (Real.cos a * co x 1 - Real.sin a * co x 2) +
      Real.cos (-a) * (Real.sin a * co x 1 + Real.cos a * co x 2) = co x 2
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination (co x 2) * Real.sin_sq_add_cos_sq a
  · rfl

/-- The rotation is continuous in the angle and the point together. -/
lemma continuous_rot {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} {g : Y → 𝕊³}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y => rot (f y) (g y) := by
  have hco : ∀ i, Continuous fun y => co (g y) i := fun i => (continuous_co i).comp hg
  exact Continuous.subtype_mk (continuous_vec4 (hco 0)
    (((Real.continuous_cos.comp hf).mul (hco 1)).sub ((Real.continuous_sin.comp hf).mul (hco 2)))
    (((Real.continuous_sin.comp hf).mul (hco 1)).add ((Real.continuous_cos.comp hf).mul (hco 2)))
    (hco 3)) _

/-- The ambient isotopy of `S³` that turns the plane of the coordinates `1` and `2` by the angle
`t π / 2` at the level `t`. -/
noncomputable def turn : 𝕊³ × unitInterval ≃ₜ 𝕊³ × unitInterval where
  toFun p := (rot ((p.2 : ℝ) * (Real.pi / 2)) p.1, p.2)
  invFun p := (rot (-((p.2 : ℝ) * (Real.pi / 2))) p.1, p.2)
  left_inv p := Prod.ext (rot_neg_rot _ _) rfl
  right_inv p := Prod.ext (by simpa using rot_neg_rot (-((p.2 : ℝ) * (Real.pi / 2))) p.1) rfl
  continuous_toFun := (continuous_rot (by fun_prop) continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_rot (by fun_prop) continuous_fst).prodMk continuous_snd

/-- The great circle `γ₂ z = (Re z, 0, Im z, 0)`. -/
noncomputable def γ₂ : Fin 1 × Circle → 𝕊³ := fun p => rot (Real.pi / 2) (γ p)

/-- Two different great circles are concordant: the great circle `γ z = (Re z, Im z, 0, 0)`
is concordant to the great circle `γ₂ z = (Re z, 0, Im z, 0)`, by the cylinder swept out by the
rotations of the plane of the coordinates `1` and `2` by the angles `t π / 2`. The two circles
are different subsets of `S³`: the point `(0, 0, 1, 0)` lies on the second only. -/
theorem T10γ : Knot.TopologicallyConcordant γ γ₂ ∧ range γ ≠ range γ₂ ∧
    ∀ z : Circle, (co (γ₂ (0, z)) 0 = (z : ℂ).re ∧ co (γ₂ (0, z)) 1 = 0) ∧
      co (γ₂ (0, z)) 2 = (z : ℂ).im ∧ co (γ₂ (0, z)) 3 = 0 := by
  have hval : ∀ z : Circle, (co (γ₂ (0, z)) 0 = (z : ℂ).re ∧ co (γ₂ (0, z)) 1 = 0) ∧
      co (γ₂ (0, z)) 2 = (z : ℂ).im ∧ co (γ₂ (0, z)) 3 = 0 := by
    intro z
    refine ⟨⟨rfl, ?_⟩, ?_, rfl⟩
    · show Real.cos (Real.pi / 2) * (z : ℂ).im - Real.sin (Real.pi / 2) * 0 = 0
      simp
    · show Real.sin (Real.pi / 2) * (z : ℂ).im + Real.cos (Real.pi / 2) * 0 = (z : ℂ).im
      simp
  refine ⟨?_, fun h => ?_, hval⟩
  · refine T10 turn (rot (Real.pi / 2)) (fun _ => rfl) (fun x => ?_) (fun x => ?_) T4γ
    · refine Prod.ext (ext_co fun i => ?_) rfl
      fin_cases i
      · rfl
      · show Real.cos (((0 : unitInterval) : ℝ) * (Real.pi / 2)) * co x 1 -
          Real.sin (((0 : unitInterval) : ℝ) * (Real.pi / 2)) * co x 2 = co x 1
        simp
      · show Real.sin (((0 : unitInterval) : ℝ) * (Real.pi / 2)) * co x 1 +
          Real.cos (((0 : unitInterval) : ℝ) * (Real.pi / 2)) * co x 2 = co x 2
        simp
      · rfl
    · show (rot (((1 : unitInterval) : ℝ) * (Real.pi / 2)) x, (1 : unitInterval)) = _
      rw [show ((1 : unitInterval) : ℝ) * (Real.pi / 2) = Real.pi / 2 by simp]
  · have hmem : γ₂ (0, Circle.exp (Real.pi / 2)) ∈ range γ := by
      rw [h]
      exact mem_range_self _
    obtain ⟨p, hp⟩ := hmem
    have h2 := congrArg (fun x => co x 2) hp
    have h3 : co (γ p) 2 = 0 := rfl
    have h4 := (hval (Circle.exp (Real.pi / 2))).2.1
    simp only [h3, h4] at h2
    rw [Circle.coe_exp] at h2
    simp [Complex.exp_mul_I] at h2

end Knot.TopologicalConcordanceSanity
