import Canon.Lemmas.ComplementaryLemmas.AdjointOperFree
import Canon.RepresentationTheory.GeometricLanglands.Oper.NilpUniversal

noncomputable section NilpUniversalTests

universe u

open PowerSeries CategoryTheory AlgebraicGeometry

namespace NilpUniversalSanity

/-- `‖(a, 0)‖ = |a|` in `ℝ × ℝ`. -/
theorem norm_fst_zero (a : ℝ) : ‖((a, 0) : ℝ × ℝ)‖ = |a| := by
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]

/-- `ξ / ‖(ξ, r)‖` on `J'` over `V = ℝ`. -/
def unitSec (p : SphericalCotangent.tautological ℝ) : ℝ := (p : ℝ × ℝ).1 / ‖(p : ℝ × ℝ)‖

/-- `unitSec` is constant on `ℝ_{>0}`-orbits. -/
theorem unitSec_invariant (p q : SphericalCotangent.tautological ℝ)
    (h : ∃ c : ℝ, 0 < c ∧ (q : ℝ × ℝ) = c • (p : ℝ × ℝ)) : unitSec p = unitSec q := by
  obtain ⟨c, hc, hq⟩ := h
  simp only [unitSec, hq, Prod.smul_fst, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  exact (mul_div_mul_left _ _ hc.ne').symm

/-- The unit-sphere trivialization of `O(-1)_∞` on `V = ℝ`: `[ξ, 0] ↦ ξ/|ξ|`. -/
def unitTriv : SphericalCotangent.InfinityTrivialization (V := ℝ) where
  sec x := Quot.lift unitSec unitSec_invariant x.1
  sec_ne_zero := by
    rintro ⟨_, p, hp0, rfl⟩
    exact div_ne_zero (fun h => p.2.2 (Prod.ext h hp0)) (norm_ne_zero_iff.2 p.2.2)
  mk_sec := by
    rintro ⟨_, p, hp0, rfl⟩
    have hn : ‖(p : ℝ × ℝ)‖ ≠ 0 := norm_ne_zero_iff.2 p.2.2
    exact Quot.sound ⟨‖(p : ℝ × ℝ)‖, (norm_nonneg _).lt_of_ne hn.symm, Prod.ext
      (by change (p : ℝ × ℝ).1 = ‖(p : ℝ × ℝ)‖ * ((p : ℝ × ℝ).1 / ‖(p : ℝ × ℝ)‖); field_simp)
      (by change (p : ℝ × ℝ).2 = ‖(p : ℝ × ℝ)‖ * 0; rw [hp0, mul_zero])⟩
  continuous_sec := (continuous_quot_lift unitSec_invariant
    ((continuous_fst.comp continuous_subtype_val).div (continuous_norm.comp continuous_subtype_val)
      fun p => norm_ne_zero_iff.2 p.2.2)).comp continuous_subtype_val

/-- The points `(±1, 0)` of `J'` over `V = ℝ`. -/
def e1 : SphericalCotangent.tautological ℝ := ⟨(1, 0), le_rfl, by simp⟩

/-- The point `(-1, 0)`. -/
def em1 : SphericalCotangent.tautological ℝ := ⟨(-1, 0), le_rfl, by simp⟩

/-- The point `(4, 2)` of `J'` over `V = ℝ`, in the class `[2, 1]` of `T*ℝ`. -/
def p42 : SphericalCotangent.tautological ℝ := ⟨(4, 2), by norm_num, by simp⟩

/-- The toy adelic group `Multiplicative ℤ` and its generator. -/
abbrev G := Multiplicative ℤ

/-- The generator `ofAdd 1`. -/
def g1 : G := Multiplicative.ofAdd 1

/-- `q : B(K) = ⊤ → T(K) = G`, the identity (`N(K)` trivial). -/
def qTop : (⊤ : Subgroup G) →* G := (⊤ : Subgroup G).subtype

/-- The point `(y, γ)` of `Q_G`. -/
def qObj (y a : G) : WhittakerPrestack G (⊤ : Subgroup G) qTop :=
  (show TwistedProd G G qTop from (y, a) : ActionCategory (⊤ : Subgroup G) (TwistedProd G G qTop))

/-- `g1` is central. -/
def zc : Subgroup.center G := ⟨g1, Subgroup.mem_center_iff.2 fun g => mul_comm g g1⟩

/-- The point `t M(O) = 1` of `Bun_{N,1}` (`N`, `M(O)` trivial). -/
def x0 : TwistedUnipotentBun (⊥ : Subgroup G) ⊥ ⊥ 1 :=
  (⟨((1 : G) : G ⧸ (⊥ : Subgroup G)), MulAction.mem_orbit_self _⟩ :
    MulAction.orbit (⊥ : Subgroup G) ((1 : G) : G ⧸ (⊥ : Subgroup G)))

section Frames

open ComplementaryLemmas BorelGaugeDatum TensorProduct

variable {ι k 𝔤 : Type*} [Fintype ι] [Field k] [CharZero k] [LieRing 𝔤] [LieAlgebra k 𝔤]
  {H : LieSubalgebra k 𝔤} {D : BorelGaugeDatum ι H} {R : Type*} [CommRing R] [Algebra k R]
  {d : ι → ℕ} {F : Type*} {A : F → OperForm D R d} {K : Type*} [Group K]
  {ev : D.arcBorel R⟦X⟧ →* K}

/-- The universal bundle is a torsor over the space of opers: the structure group `K` acts simply
transitively on the frames of an oper.
Catalogue: rt-con-universal-bundle-classifying-map-op-nilp-g. -/
theorem existsUnique_act_eq (x y : D.OperFrame A ev) (h : OperFrame.proj x = OperFrame.proj y) :
    ∃! c, OperFrame.act c x = y :=
  AdjointOper.existsUnique_act x y h

/-- The map `B(R⟦t⟧) → B(R)` is onto: `P_B` has the structure group `B(R)`.
Catalogue: rt-con-universal-bundle-classifying-map-op-nilp-g. -/
theorem borelAtZero_surjective (D : BorelGaugeDatum ι H) :
    Function.Surjective (D.borelAtZero R) := by
  intro g
  let φ : R →ₐ[k] R⟦X⟧ := (Algebra.ofId R R⟦X⟧).restrictScalars k
  have h (x : R ⊗[k] 𝔤) : (atZero k R).toLinearMap.rTensor 𝔤 (φ.toLinearMap.rTensor 𝔤 x) = x := by
    have : (atZero k R).toLinearMap ∘ₗ φ.toLinearMap = LinearMap.id :=
      LinearMap.ext fun r => constantCoeff_C r
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, this, LinearMap.rTensor_id,
      LinearMap.id_apply]
  refine ⟨⟨_, D.autMap_mem φ g.2⟩, Subtype.ext <| Units.ext <| LinearMap.ext fun x => ?_⟩
  conv_lhs => rw [← h x]
  exact ((endMap_apply _ _ _).trans (congrArg _ (endMap_apply φ _ x))).trans (h _)

/-- In the frame `1` the universal connection is `t∂_t + A`.
Catalogue: rt-con-universal-g-bundle-connection-op-rs-g-b-b-reductions. -/
theorem connection_one {K : Subgroup (LinearMap.GeneralLinearGroup R⟦X⟧ (R⟦X⟧ ⊗[k] 𝔤))}
    (hK : D.arcBorel R⟦X⟧ ≤ K) (a : F) :
    OperFrame.connection hK (Quot.mk _ (a, 1) : D.OperFrame A _) =
      eulerConnection (operMatrix (A a)) :=
  LinearMap.ext fun _ => rfl

/-- A change of frame conjugates the universal connection.
Catalogue: rt-con-universal-g-bundle-connection-op-rs-g-b-b-reductions. -/
theorem connection_act {K : Subgroup (LinearMap.GeneralLinearGroup R⟦X⟧ (R⟦X⟧ ⊗[k] 𝔤))}
    (hK : D.arcBorel R⟦X⟧ ≤ K) (c : K) (x : D.OperFrame A (Subgroup.inclusion hK)) (y) :
    c.1.1 (OperFrame.connection hK (OperFrame.act c x) y) =
      OperFrame.connection hK x (c.1.1 y) := by
  obtain ⟨a, g⟩ := x
  have h (z) : c.1.1 ((g * c).1⁻¹.1 z) = g.1⁻¹.1 z := by
    rw [Subgroup.coe_mul, mul_inv_rev, ← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel_left]
  exact h _

section

variable {G : Type*} [Group G] {K K' : Subgroup G} {ev : D.arcBorel R⟦X⟧ →* K} (hK : K ≤ K')

/-- The map `F_K → F_{K'}` lies over the space of opers.
Catalogue: rt-con-universal-g-bundle-connection-op-rs-g-b-b-reductions. -/
theorem proj_ofLE (x : D.OperFrame A ev) :
    OperFrame.proj (OperFrame.ofLE hK x) = OperFrame.proj x := by
  obtain ⟨_⟩ := x
  rfl

/-- The map `F_K → F_{K'}` is equivariant for `K`.
Catalogue: rt-con-universal-g-bundle-connection-op-rs-g-b-b-reductions. -/
theorem ofLE_act (c : K) (x : D.OperFrame A ev) :
    OperFrame.ofLE hK (OperFrame.act c x) =
      OperFrame.act (Subgroup.inclusion hK c) (OperFrame.ofLE hK x) := by
  obtain ⟨_⟩ := x
  exact congrArg (Quot.mk _) (Prod.ext rfl (map_mul _ _ _))

/-- A reduction: `F_K` is a subbundle of `F_{K'}`.
Catalogue: rt-con-universal-g-bundle-connection-op-rs-g-b-b-reductions. -/
theorem ofLE_injective : Function.Injective (OperFrame.ofLE (A := A) (ev := ev) hK) := by
  intro x y h
  obtain ⟨c, rfl, -⟩ := existsUnique_act_eq x y (by rw [← proj_ofLE hK, h, proj_ofLE])
  have h₁ : OperFrame.act (1 : K') (OperFrame.ofLE hK x) = OperFrame.ofLE hK x := by
    obtain ⟨_⟩ := x
    exact congrArg (Quot.mk _) (Prod.ext rfl (mul_one _))
  rw [ofLE_act] at h
  have := (existsUnique_act_eq _ _ rfl).unique h₁ h.symm
  have hc : c = 1 := Subgroup.inclusion_injective hK (this.symm.trans (map_one _).symm)
  obtain ⟨_⟩ := x
  rw [hc]
  exact congrArg (Quot.mk _) (Prod.ext rfl (mul_one _).symm)

end

section SlTwo

open AdjointOper LieAlgebra.SpecialLinear

variable (k)

/-- The images of two frames under the classifying map of `𝔰𝔩₂` are the opers below them, and
`t∂_t + t f + v(t) e` is told from `t∂_t + t f + w(t) e`.
Catalogue: rt-con-universal-bundle-classifying-map-op-nilp-g. -/
theorem nilpClassifyingMap_sl_two [IsReduced R] (v w : R⟦X⟧) (g h : (slTwoDatum k).arcBorel R) :
    (slTwoDatum k).nilpClassifyingMap (Quot.mk _ (normalForm k v, g)) =
        Quot.mk _ (normalForm k v) ∧
      ((slTwoDatum k).nilpClassifyingMap (Quot.mk _ (normalForm k v, g)) =
        (slTwoDatum k).nilpClassifyingMap (Quot.mk _ (normalForm k w, h)) ↔ v = w) :=
  ⟨rfl, (bijective_normalForm k).1.eq_iff⟩

/-- Minus the determinant, the invariant function on `R ⊗ 𝔰𝔩₂`. -/
def slTwoInvariant (x : R ⊗[k] sl (Fin 2) k) : R :=
  entry k 0 0 x ^ 2 + entry k 0 1 x * entry k 1 0 x

/-- The connection `t∂_t + f + y(t) h + z(t) e` for `𝔰𝔩₂`. -/
def regSingForm (y z : R⟦X⟧) : OperForm (slTwoDatum k) R 0 where
  φ _ := 1
  isUnit_φ _ := by rw [map_one]; exact isUnit_one
  q := comb k 0 y z
  q_mem := (comb_mem_borel_iff k _ _ _).2 rfl

/-- For `𝔰𝔩₂` the residue of `t∂_t + f + y(t) h + z(t) e` lies over the class of `ν h` in `𝔥//W`
exactly when `y(0)² + z(0) = ν²`.
Catalogue: rt-con-universal-g-bundle-connection-op-rs-g-b-b-reductions. -/
theorem mem_regSingForms_sl_two_iff (y z : R⟦X⟧) (ν : R) :
    regSingForm k y z ∈ (slTwoDatum k).regSingForms R (slTwoInvariant k)
      (slTwoInvariant k (comb k 0 ν 0)) ↔ constantCoeff y ^ 2 + constantCoeff z = ν ^ 2 := by
  have h (x y z : R) : slTwoInvariant k (comb k x y z) = y ^ 2 + z * x := by
    obtain ⟨h₁, h₂, h₃⟩ := entry_comb k x y z
    rw [slTwoInvariant, h₁, h₂, h₃]
  change slTwoInvariant k _ = _ ↔ _
  rw [operMatrix_eq k _ rfl, rTensor_comb, h, h, zero_mul, add_zero, Pi.zero_apply, pow_zero,
    one_mul, show constantCoeff ((regSingForm k y z).φ ()) = 1 from map_one _, mul_one]

/-- The forms `t∂_t + f + h` and `t∂_t + f - h` lie over the class of `h`, the form `t∂_t + f` does
not: a class is an orbit of the Weyl group.
Catalogue: rt-con-universal-g-bundle-connection-op-rs-g-b-b-reductions. -/
theorem regSingForm_one_mem :
    regSingForm k (1 : k⟦X⟧) 0 ∈ (slTwoDatum k).regSingForms k (slTwoInvariant k)
        (slTwoInvariant k (comb k 0 1 0)) ∧
      regSingForm k (-1 : k⟦X⟧) 0 ∈ (slTwoDatum k).regSingForms k (slTwoInvariant k)
        (slTwoInvariant k (comb k 0 1 0)) ∧
      regSingForm k (0 : k⟦X⟧) 0 ∉ (slTwoDatum k).regSingForms k (slTwoInvariant k)
        (slTwoInvariant k (comb k 0 1 0)) := by
  simp [mem_regSingForms_sl_two_iff]

end SlTwo

end Frames

/-- `(1, 0) ∈ J'`, `(0, 0) ∉ J'`, `(1, -1) ∉ J'`.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
theorem tautological_example : ((1 : ℝ), (0 : ℝ)) ∈ SphericalCotangent.tautological ℝ ∧
    ((0 : ℝ), (0 : ℝ)) ∉ SphericalCotangent.tautological ℝ ∧
    ((1 : ℝ), (-1 : ℝ)) ∉ SphericalCotangent.tautological ℝ := by
  refine ⟨⟨le_rfl, by simp⟩, fun h => h.2 rfl, fun h => ?_⟩
  have := h.1
  norm_num at this

/-- `T^∞ℝ` has the two points `[±1, 0]`: `T̄*X` is the sphere, not the projective, compactification.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
theorem sphericalCotangent_one_ne_neg_one :
    (Quot.mk _ e1 : SphericalCotangent ℝ) ≠ Quot.mk _ em1 := by
  intro h
  have := congrArg (Quot.lift (fun p : SphericalCotangent.tautological ℝ =>
    SignType.sign (p : ℝ × ℝ).1) (by
      rintro p q ⟨c, hc, hq⟩
      simp only [hq, Prod.smul_fst, smul_eq_mul, sign_mul, sign_pos hc, one_mul])) h
  change SignType.sign (1 : ℝ) = SignType.sign (-1 : ℝ) at this
  simp at this

/-- `T*X ⊂ T̄*X` is injective at `1 ≠ 2`.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
theorem ofCotangent_one_ne_two :
    SphericalCotangent.ofCotangent (1 : ℝ) ≠ SphericalCotangent.ofCotangent 2 := by
  intro h
  have := congrArg (Quot.lift (fun p : SphericalCotangent.tautological ℝ =>
    (p : ℝ × ℝ).1 / (p : ℝ × ℝ).2) (by
      rintro p q ⟨c, hc, hq⟩
      simp only [hq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact (mul_div_mul_left _ _ hc.ne').symm)) h
  change (1 : ℝ) / 1 = 2 / 1 at this
  norm_num at this

/-- `[1, 0] ∈ T^∞ℝ` and `[0, 1] ∉ T^∞ℝ`.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
theorem infinity_example : (Quot.mk _ e1 : SphericalCotangent ℝ) ∈ SphericalCotangent.infinity ∧
    SphericalCotangent.ofCotangent (0 : ℝ) ∉ SphericalCotangent.infinity := by
  refine ⟨⟨e1, rfl, rfl⟩, ?_⟩
  rintro ⟨p, hp, hpx⟩
  have := congrArg (Quot.lift (fun p : SphericalCotangent.tautological ℝ =>
    if (p : ℝ × ℝ).2 = 0 then (0 : ℝ) else 1) (by
      rintro p q ⟨c, hc, hq⟩
      simp only [hq, Prod.smul_snd, smul_eq_mul, mul_eq_zero, hc.ne', false_or])) hpx
  change (if (p : ℝ × ℝ).2 = 0 then (0 : ℝ) else 1) = if (1 : ℝ) = 0 then 0 else 1 at this
  simp [hp] at this

/-- The unit-sphere trivialization has `S*ℝ = {1, -1}`.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
theorem unitTriv_sphere :
    unitTriv.sphere = Set.range unitTriv.sec ∧ unitTriv.sphere = {1, -1} := by
  refine ⟨rfl, Set.ext fun ξ => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨_, p, hp0, rfl⟩, rfl⟩
    change (p : ℝ × ℝ).1 / ‖(p : ℝ × ℝ)‖ ∈ ({1, -1} : Set ℝ)
    have hne : (p : ℝ × ℝ).1 ≠ 0 := fun h => p.2.2 (Prod.ext h hp0)
    have hp : (p : ℝ × ℝ) = ((p : ℝ × ℝ).1, 0) := Prod.ext rfl hp0
    rw [hp, norm_fst_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases lt_or_gt_of_ne hne with h | h
    · right; rw [abs_of_neg h, div_neg, div_self hne]
    · left; rw [abs_of_pos h, div_self hne]
  · rintro (rfl | rfl)
    · refine ⟨⟨_, e1, rfl, rfl⟩, ?_⟩
      change (1 : ℝ) / ‖((1 : ℝ), (0 : ℝ))‖ = 1
      rw [norm_fst_zero]; norm_num
    · refine ⟨⟨_, em1, rfl, rfl⟩, ?_⟩
      change (-1 : ℝ) / ‖((-1 : ℝ), (0 : ℝ))‖ = -1
      rw [norm_fst_zero]; norm_num

/-- `T^∞ℝ ≃ S*ℝ` sends `[1, 0]` to `1`.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
theorem unitTriv_toSphere : (unitTriv.toSphere ⟨_, e1, rfl, rfl⟩ : ℝ) = 1 := by
  change (1 : ℝ) / ‖((1 : ℝ), (0 : ℝ))‖ = 1
  rw [norm_fst_zero]; norm_num

/-- The finite coordinate inverts `T*X ⊂ T̄*X`: `finiteCoord (ofCotangent ξ) = ξ`.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
theorem finiteCoord_ofCotangent {V : Type*} [AddCommGroup V] [Module ℝ V] (ξ : V) :
    SphericalCotangent.finiteCoord (SphericalCotangent.ofCotangent ξ) = ξ := by
  change (1 : ℝ)⁻¹ • ξ = ξ
  rw [inv_one, one_smul]

/-- On `V = ℝ`, `finiteCoord [4, 2] = 4/2 = 2`, not `4` or `8`.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
theorem finiteCoord_p42 : SphericalCotangent.finiteCoord (Quot.mk _ p42) = (2 : ℝ) := by
  change (2 : ℝ)⁻¹ • (4 : ℝ) = 2
  norm_num

/-- The trivialization `[ξ, r] ↦ (ξ/r, 1)` sends `[4, 2]` to `(2, 1)`.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
theorem cotangentSection_finiteCoord_p42 :
    (SphericalCotangent.cotangentSection
      (SphericalCotangent.finiteCoord (Quot.mk _ p42)) : ℝ × ℝ) = (2, 1) := by
  rw [finiteCoord_p42]
  rfl

/-- `(2, 1)` lies over `[4, 2]`: `cotangentSection ∘ finiteCoord` is a section of `O(-1)` there.
Catalogue: rt-con-tautological-r-bundle-o-t-x-identification-divisor-infinity-. -/
theorem mk_cotangentSection_finiteCoord_p42 :
    (Quot.mk _ (SphericalCotangent.cotangentSection
      (SphericalCotangent.finiteCoord (Quot.mk _ p42))) : SphericalCotangent ℝ) =
      Quot.mk _ p42 := by
  refine Quot.sound ⟨2, two_pos, ?_⟩
  rw [cotangentSection_finiteCoord_p42]
  change ((4 : ℝ), (2 : ℝ)) = (2 : ℝ) • ((2 : ℝ), (1 : ℝ))
  norm_num

/-- `2 ∈ ℚˣ` acts on `ǧ^∨ ⊂ Λ(ǧ^∨)` by `2⁻¹` (coadjoint) for `ℚˣ` acting on `ǧ = ℚ` by scaling.
Catalogue: rt-def-local-spectral-hecke-stack-hecke-loc-x. -/
theorem localSpectralHecke_two_ι :
    (Representation.ofDistribMulAction ℚ ℚˣ ℚ).localSpectralHecke (Units.mk0 2 two_ne_zero)
      (ExteriorAlgebra.ι ℚ (LinearMap.id : Module.Dual ℚ ℚ)) =
      (2⁻¹ : ℚ) • ExteriorAlgebra.ι ℚ (LinearMap.id : Module.Dual ℚ ℚ) := by
  change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℚ _) = _
  rw [ExteriorAlgebra.map_apply_ι, ← map_smul]
  congr 1

/-- For `ℚˣ` scaling `ǧ = ℚ²`, `2` acts on the degree-`2` element `ι e₀^∨ ι e₁^∨` by `4⁻¹`:
`Ǧ` acts on `Λ(ǧ^∨)` by algebra maps, not only on `ǧ^∨`.
Catalogue: rt-def-local-spectral-hecke-stack-hecke-loc-x. -/
theorem localSpectralHecke_two_ι_mul_ι :
    (Representation.ofDistribMulAction ℚ ℚˣ (Fin 2 → ℚ)).localSpectralHecke
      (Units.mk0 2 two_ne_zero)
      (ExteriorAlgebra.ι ℚ (LinearMap.proj 0 : Module.Dual ℚ (Fin 2 → ℚ)) *
        ExteriorAlgebra.ι ℚ (LinearMap.proj 1 : Module.Dual ℚ (Fin 2 → ℚ))) =
      (4⁻¹ : ℚ) • (ExteriorAlgebra.ι ℚ (LinearMap.proj 0 : Module.Dual ℚ (Fin 2 → ℚ)) *
        ExteriorAlgebra.ι ℚ (LinearMap.proj 1 : Module.Dual ℚ (Fin 2 → ℚ))) := by
  have hd (a : Module.Dual ℚ (Fin 2 → ℚ)) :
      (Representation.ofDistribMulAction ℚ ℚˣ (Fin 2 → ℚ)).dual (Units.mk0 2 two_ne_zero) a =
        (2⁻¹ : ℚ) • a := by
    ext v
    simp [Representation.dual_apply, Module.Dual.transpose_apply, Units.smul_def]
  change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℚ _ * ExteriorAlgebra.ι ℚ _) = _
  rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, hd, hd, map_smul,
    map_smul, smul_mul_smul_comm]
  norm_num

/-- Degenerate case: the trivial representation (the adjoint representation of a torus `Ǧ`) acts
as the identity on `Λ(ǧ^∨)`.
Catalogue: rt-def-local-spectral-hecke-stack-hecke-loc-x. -/
theorem localSpectralHecke_trivial {k G 𝔤 : Type*} [Field k] [Group G] [AddCommGroup 𝔤]
    [Module k 𝔤] (g : G) :
    (Representation.trivial k G 𝔤).localSpectralHecke g = LinearMap.id := by
  have h : (Representation.trivial k G 𝔤).dual g = LinearMap.id := by
    ext f v
    simp only [Representation.dual_apply, Module.Dual.transpose_apply,
      LinearMap.coe_comp, Function.comp_apply, Representation.trivial_apply, LinearMap.id_coe,
      id_eq]
  change (ExteriorAlgebra.map _).toLinearMap = _
  rw [h, ExteriorAlgebra.map_id, AlgHom.toLinearMap_id]

/-- `(1, 1) ≇ (g, 1)` in `Q_G` for `N(K) = 1`: `γ` is data, `Q_G ≠ Bun_G^{B-gen}`.
Catalogue: rt-con-prestack-q-g. -/
theorem whittakerPrestack_not_iso : IsEmpty (qObj 1 1 ⟶ qObj g1 1) := ⟨fun f => by
  obtain ⟨b, hb⟩ := f
  let b' : (⊤ : Subgroup G) := b
  have h : ((b' : G) * 1, (b' : G) * 1) = (g1, (1 : G)) := hb
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [mul_one] at h1 h2
  exact absurd (h1.symm.trans h2) (by decide)⟩

/-- `b = g` maps `(1, 1)` to `(g, q(g))` in `Q_G`.
Catalogue: rt-con-prestack-q-g. -/
theorem whittakerPrestack_iso : Nonempty (qObj 1 1 ⟶ qObj g1 g1) :=
  ⟨⟨⟨g1, Subgroup.mem_top _⟩, show (_, _) = (g1, g1) by simp [qObj, qTop]⟩⟩

section GenericBorel

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 𝓑 𝒯 : Over X} [GrpObj 𝒢] [GrpObj 𝓑] [GrpObj 𝒯]
  {iB : 𝓑 ⟶ 𝒢} [IsMonHom iB] {qT : 𝓑 ⟶ 𝒯} [IsMonHom qT]

/-- Over a nonempty `T` the open `U` of a generic reduction is nonempty.
Catalogue: rt-not-induced-borel-torus-bundles-generic-reduction. -/
theorem genericBorelReduction_nonempty_U (r : GenericBorelReduction p iB qT) (t : r.base.left) :
    ∃ y, y ∈ r.U := by
  obtain ⟨y, hy, -⟩ := r.meets_fibres t
  exact ⟨y, hy⟩

/-- Over a nonempty `T` the `B`-bundle `P_{B,U}` has a point.
Catalogue: rt-not-induced-borel-torus-bundles-generic-reduction. -/
theorem genericBorelReduction_nonempty_borel (r : GenericBorelReduction p iB qT)
    (t : r.base.left) : Nonempty r.borel.tot.left := by
  obtain ⟨y, hy, -⟩ := r.meets_fibres t
  have hy' : y ∈ Set.range r.U.ι := by rw [Scheme.Opens.range_ι]; exact hy
  obtain ⟨v, -⟩ := hy'
  obtain ⟨e, -⟩ := r.borel.surjective.surj v
  exact ⟨e⟩

end GenericBorel

/-- With `N(A)`, `M(O)` trivial, `Bun_{N,1}` is the single point `1`.
Catalogue: rt-con-translation-map-transl-p-bunn-m-z-bunn-z. -/
theorem twistedUnipotentBun_back (x : TwistedUnipotentBun (⊥ : Subgroup G) ⊥ ⊥ 1) :
    (x.back : G ⧸ (⊥ : Subgroup G)) = ((1 : G) : G ⧸ (⊥ : Subgroup G)) := by
  obtain ⟨m, hm⟩ := x.back.2
  change ((m : G) • ((1 : G) : G ⧸ (⊥ : Subgroup G))) = _ at hm
  rw [← hm, Subgroup.mem_bot.1 m.2, one_smul]

/-- `transl_z` sends `1` to `z = g1`.
Catalogue: rt-con-translation-map-transl-p-bunn-m-z-bunn-z. -/
theorem centralTranslation_x0 :
    (((centralTranslation ⊥ ⊥ ⊥ zc 1).obj x0).back : G ⧸ (⊥ : Subgroup G)) =
      (g1 : G ⧸ (⊥ : Subgroup G)) := by
  change (g1 : G) • ((1 : G) : G ⧸ (⊥ : Subgroup G)) = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

/-- `transl_z` moves the point: `z 1 ≠ 1` in `M(A)/M(O)`.
Catalogue: rt-con-translation-map-transl-p-bunn-m-z-bunn-z. -/
theorem centralTranslation_ne :
    (((centralTranslation ⊥ ⊥ ⊥ zc 1).obj x0).back : G ⧸ (⊥ : Subgroup G)) ≠
      ((1 : G) : G ⧸ (⊥ : Subgroup G)) := by
  rw [centralTranslation_x0, Ne, QuotientGroup.eq, Subgroup.mem_bot]
  decide

end NilpUniversalSanity

end NilpUniversalTests
