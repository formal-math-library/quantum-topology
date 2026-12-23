import Canon.RingTheory.FormalGroup.TateModule.Endomorphism

noncomputable section

open scoped NNReal

namespace FormalGroup.TateEndSanity

open FormalGroup

section Helpers

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `cX` as an endomorphism of `Ĝ_a` base-changed along `f : R → S`, for `c ∈ S`. -/
def gaScalar (f : R →+* S) (c : S) : ((𝔾ₐ (R := R)).map f).Hom ((𝔾ₐ (R := R)).map f) where
  toPowerSeries := c • PowerSeries.X
  constantCoeff_eq_zero := by simp
  map_add := by
    have hP : ((𝔾ₐ (R := R)).map f).toPowerSeries =
        MvPowerSeries.X 0 + MvPowerSeries.X 1 := by simp
    have hs (i : Fin 2) : (c • PowerSeries.X : PowerSeries S).subst
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) S) = c • MvPowerSeries.X i := by
      rw [PowerSeries.subst_smul (PowerSeries.HasSubst.X i),
        PowerSeries.subst_X (PowerSeries.HasSubst.X i)]
    have ha : PowerSeries.HasSubst (MvPowerSeries.X 0 + MvPowerSeries.X 1 :
        MvPowerSeries (Fin 2) S) := PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
    have hb : MvPowerSeries.HasSubst fun i : Fin 2 ↦ c • (MvPowerSeries.X i :
        MvPowerSeries (Fin 2) S) := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp
    simp_rw [hP, hs]
    rw [PowerSeries.subst_smul ha, PowerSeries.subst_X ha, MvPowerSeries.subst_add hb,
      MvPowerSeries.subst_X hb, MvPowerSeries.subst_X hb, smul_add]

/-- The jacobian of `cX` is `c`. -/
theorem gaScalar_jacobian (f : R →+* S) (c : S) : (gaScalar f c).jacobian = c := by
  simp [gaScalar, Hom.jacobian]

/-- The zero homomorphism `0 : F → G`. -/
def zeroHom (F G : FormalGroup R) : F.Hom G where
  toPowerSeries := 0
  constantCoeff_eq_zero := map_zero _
  map_add := by
    rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero
      F.zero_constantCoeff), map_zero]
    simp_rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X _), map_zero]
    exact (MvPowerSeries.subst_zero_of_constantCoeff_zero G.zero_constantCoeff).symm

/-- The base change `f_* α : f_* F → f_* G` of a homomorphism `α : F → G` along
`f : R → S`, the series `α` with coefficients mapped by `f`. -/
def homMap (f : R →+* S) {F G : FormalGroup R} (α : F.Hom G) : (F.map f).Hom (G.map f) where
  toPowerSeries := PowerSeries.map f α.toPowerSeries
  constantCoeff_eq_zero := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, α.constantCoeff_eq_zero, map_zero]
  map_add := by
    have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
    have hb : MvPowerSeries.HasSubst fun i : Fin 2 ↦ α.toPowerSeries.subst
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
          α.constantCoeff_eq_zero
    have h := congrArg (MvPowerSeries.map f) α.map_add
    rw [PowerSeries.map_subst hF, MvPowerSeries.map_subst hb] at h
    simp only [map_toPowerSeries]
    rw [h]
    congr 1
    funext i
    rw [PowerSeries.map_subst (PowerSeries.HasSubst.X i), MvPowerSeries.map_X]

variable {B : Type*} [CommRing B] [UniformSpace B]

/-- `x +_{Ĝ_a} y = x + y`. -/
theorem evalAdd_Ga (x y : B) : (𝔾ₐ (R := ℤ)).evalAdd x y = x + y := by
  have h : ((𝔾ₐ (R := ℤ)).map (algebraMap ℤ B)).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) B) :
        MvPowerSeries (Fin 2) B) := by
    simp
  rw [FormalGroup.evalAdd, h, MvPowerSeries.eval₂_coe]
  simp

/-- `[n]_{Ĝ_a}(x) = n x`. -/
theorem nsmulEval_Ga (x : B) (n : ℕ) : (𝔾ₐ (R := ℤ)).nsmulEval x n = n * x := by
  induction n with
  | zero => simp [FormalGroup.nsmulEval]
  | succ n ih => simp only [FormalGroup.nsmulEval, ih, evalAdd_Ga]; push_cast; ring

end Helpers

section Galois

variable {A : Type*} [CommRing A] (K : Type*) [NontriviallyNormedField K] [CompleteSpace K]
  [IsUltrametricDist K]

attribute [local instance] AlgebraicClosure.spectralValued

variable (F : FormalGroup A)

/-- The formula of (35.4.1): `γ(x_0, x_1, …) = (γx_0, γx_1, …)` on sequences of points.
Catalogue: ht-con-the-galois-action-and-topology-on-t-f-and-v-f. -/
theorem galois_smul_seq_apply (γ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : ℕ → F.Points (AlgebraicClosure K)) (n : ℕ) :
    (((γ • x) n).val : AlgebraicClosure K) = γ ((x n).val : AlgebraicClosure K) := rfl

/-- `Γ` acts by isometries: `v(γ x) = v(x)` for `x ∈ F(K_sc)`.
Catalogue: ht-con-the-galois-action-and-topology-on-t-f-and-v-f. -/
theorem galois_v_smul (γ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : F.Points (AlgebraicClosure K)) :
    Valued.v ((γ • x).val : AlgebraicClosure K) = Valued.v (x.val : AlgebraicClosure K) :=
  NNReal.eq (spectralNorm_eq_of_equiv γ _).symm

/-- `Γ` fixes the points of `F(K_sc)` lying in `K`.
Catalogue: ht-con-the-galois-action-and-topology-on-t-f-and-v-f. -/
theorem galois_smul_eq_of_eq_algebraMap (γ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : F.Points (AlgebraicClosure K)) (k : K)
    (hx : (x.val : AlgebraicClosure K) = algebraMap K (AlgebraicClosure K) k) : γ • x = x :=
  IdealPoint.ext (Subtype.ext (by
    change γ (x.val : AlgebraicClosure K) = (x.val : AlgebraicClosure K)
    rw [hx, AlgEquiv.commutes]))

end Galois

section Topology

variable {A : Type*} [CommRing A] (L : Type*) [Field L] [Valued L ℝ≥0]
  [Algebra A (Valued.integer L)] (F : FormalGroup A) (p : ℕ)

/-- The cosets `{x ∈ V(F) | x_n = a}` of the subgroups `U_n` are open in `V(F)`.
Catalogue: ht-con-the-galois-action-and-topology-on-t-f-and-v-f. -/
theorem isOpen_rationalTateModule_coord (n : ℕ) (a : F.Points L) :
    IsOpen {x : F.rationalTateModule L p | (x : ℕ → F.Points L) n = a} := by
  let _ : TopologicalSpace (F.Points L) := ⊥
  have _ : DiscreteTopology (F.Points L) := ⟨rfl⟩
  have h : IsOpen {y : ℕ → F.Points L | y n = a} :=
    (isOpen_discrete ({a} : Set (F.Points L))).preimage
      (continuous_apply (A := fun _ : ℕ ↦ F.Points L) n)
  exact isOpen_induced h

/-- `V(F)` is Hausdorff (as `ℚ_p^h` is).
Catalogue: ht-con-the-galois-action-and-topology-on-t-f-and-v-f. -/
theorem t2Space_rationalTateModule : T2Space (F.rationalTateModule L p) := by
  let _ : TopologicalSpace (F.Points L) := ⊥
  have _ : DiscreteTopology (F.Points L) := ⟨rfl⟩
  exact Topology.IsEmbedding.t2Space (f := Subtype.val) ⟨⟨rfl⟩, Subtype.val_injective⟩

/-- The cylinders `{x ∈ T(F) | x_n = a}` are open in `T(F)` (each `F(L)` discrete).
Catalogue: ht-con-the-galois-action-and-topology-on-t-f-and-v-f. -/
theorem isOpen_tateModuleLimit_coord (n : ℕ) (a : F.Points L) :
    IsOpen {x : F.tateModuleLimit L p | (x : ℕ → F.Points L) n = a} := by
  let _ : TopologicalSpace (F.Points L) := ⊥
  have _ : DiscreteTopology (F.Points L) := ⟨rfl⟩
  have h : IsOpen {y : ℕ → F.Points L | y n = a} :=
    (isOpen_discrete ({a} : Set (F.Points L))).preimage
      (continuous_apply (A := fun _ : ℕ ↦ F.Points L) n)
  exact isOpen_induced h

/-- `T(F)` is Hausdorff (as `ℤ_p^h` is).
Catalogue: ht-con-the-galois-action-and-topology-on-t-f-and-v-f. -/
theorem t2Space_tateModuleLimit : T2Space (F.tateModuleLimit L p) := by
  let _ : TopologicalSpace (F.Points L) := ⊥
  have _ : DiscreteTopology (F.Points L) := ⟨rfl⟩
  exact Topology.IsEmbedding.t2Space (f := Subtype.val) ⟨⟨rfl⟩, Subtype.val_injective⟩

variable (K : Type*) [Field K] [Algebra K L]

/-- Every torsion point lies in `K(Λ(F))`.
Catalogue: ht-con-galois-representation-on-the-tate-module-of-a-formal-group-l. -/
theorem torsionPoint_mem_torsionField (x : F.Points L) (hx : x ∈ F.torsionPoints L) :
    (x.val : L) ∈ F.torsionField L K :=
  IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩

/-- `K(Λ(F))` is the least intermediate field containing `Λ(F)`.
Catalogue: ht-con-galois-representation-on-the-tate-module-of-a-formal-group-l. -/
theorem torsionField_le (E : IntermediateField K L)
    (hE : ∀ x ∈ F.torsionPoints L, (x.val : L) ∈ E) : F.torsionField L K ≤ E :=
  IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨x, hx, rfl⟩; exact hE x hx)

/-- In characteristic `0`, `Λ(Ĝ_a) = 0`, so `K(Λ(Ĝ_a)) = K`.
Catalogue: ht-con-galois-representation-on-the-tate-module-of-a-formal-group-l. -/
theorem torsionField_Ga [CharZero L] : (𝔾ₐ (R := ℤ)).torsionField L K = ⊥ := by
  refine le_bot_iff.1 (torsionField_le L _ K ⊥ fun x hx ↦ ?_)
  obtain ⟨n, hn, h⟩ := hx
  rw [nsmulEval_Ga] at h
  have h' : (n : L) * (x.val : L) = 0 := by exact_mod_cast congrArg Subtype.val h
  rw [(mul_eq_zero.1 h').resolve_left (Nat.cast_ne_zero.2 hn.ne')]
  exact zero_mem _

variable {L}

/-- Every homomorphism `α : F → G` over `A` gives an element of `HOM(F, G)`, with series `α`
(coefficients mapped to `A(L)`).
Catalogue: ht-def-hom-and-end-over-k-sc. -/
theorem integerHom_of_hom (G : FormalGroup A) (α : F.Hom G) :
    ∃ β : F.IntegerHom L G,
      β.toPowerSeries = PowerSeries.map (algebraMap A (Valued.integer L)) α.toPowerSeries :=
  ⟨homMap _ α, rfl⟩

/-- In characteristic `0`, `X + X^2 ∉ END(Ĝ_a)` over `A(L)`: it would need
`(X + Y) + (X + Y)^2 = X + X^2 + Y + Y^2`, i.e. `2XY = 0` (in characteristic `2` it is one).
Catalogue: ht-def-hom-and-end-over-k-sc. -/
theorem integerEnd_Ga_ne_X_add_X_sq [CharZero L] :
    ¬ ∃ α : (𝔾ₐ (R := ℤ)).IntegerEnd L,
      α.toPowerSeries = PowerSeries.X + PowerSeries.X ^ 2 := by
  rintro ⟨α, hα⟩
  have hP : ((𝔾ₐ (R := ℤ)).map (algebraMap ℤ (Valued.integer L))).toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 := by simp
  have hs {a : MvPowerSeries (Fin 2) (Valued.integer L)} (ha : PowerSeries.HasSubst a) :
      (PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries (Valued.integer L)).subst a = a + a ^ 2 := by
    rw [← PowerSeries.coe_substAlgHom ha, map_add, map_pow, PowerSeries.substAlgHom_X]
  have h := α.map_add
  rw [hα, hP] at h
  have ha : PowerSeries.HasSubst (MvPowerSeries.X 0 + MvPowerSeries.X 1 :
      MvPowerSeries (Fin 2) (Valued.integer L)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  simp_rw [hs ha, hs (PowerSeries.HasSubst.X _)] at h
  have hb : MvPowerSeries.HasSubst fun i : Fin 2 ↦ (MvPowerSeries.X i + MvPowerSeries.X i ^ 2 :
      MvPowerSeries (Fin 2) (Valued.integer L)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp
  rw [MvPowerSeries.subst_add hb, MvPowerSeries.subst_X hb, MvPowerSeries.subst_X hb] at h
  have h2 : (2 : MvPowerSeries (Fin 2) (Valued.integer L)) * MvPowerSeries.X 0 *
      MvPowerSeries.X 1 = 0 := by linear_combination h
  rw [MvPowerSeries.X_def, MvPowerSeries.X_def, ← map_ofNat MvPowerSeries.C 2,
    ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial,
    MvPowerSeries.monomial_mul_monomial] at h2
  have h3 := congrArg (MvPowerSeries.coeff (0 + Finsupp.single 0 1 + Finsupp.single 1 1)) h2
  rw [MvPowerSeries.coeff_monomial_same, map_zero, mul_one, mul_one] at h3
  have h4 := congrArg (fun y : Valued.integer L ↦ (y : L)) h3
  norm_num at h4

/-- `END(Ĝ_a)` over `A(L)` contains `cX` for every `c ∈ A(L)` (not only `c ∈ ℤ`).
Catalogue: ht-def-hom-and-end-over-k-sc. -/
theorem integerEnd_Ga_jacobian (c : Valued.integer L) :
    ∃ α : (𝔾ₐ (R := ℤ)).IntegerEnd L, α.jacobian = c :=
  ⟨gaScalar _ c, gaScalar_jacobian _ c⟩

/-- `α(x) = x` for `α = X`, the identity.
Catalogue: ht-con-isogeny-of-formal-groups. -/
theorem evalPoint_id (x : F.Points L) : (Hom.id F).evalPoint L x = x := by
  have h : MvPowerSeries.eval₂ (RingHom.id (Valued.integer L)) (fun _ ↦ x.val)
      (PowerSeries.map (algebraMap A (Valued.integer L)) (Hom.id F).toPowerSeries) = x.val := by
    rw [show (Hom.id F).toPowerSeries = PowerSeries.X from rfl, PowerSeries.map_X]
    exact MvPowerSeries.eval₂_X _ _ ()
  unfold Hom.evalPoint
  dsimp only
  split_ifs with hy
  · exact IdealPoint.ext h
  · exact (hy (by rw [h]; exact x.mem)).elim

/-- `α(x) = 0` for `α = 0`.
Catalogue: ht-con-isogeny-of-formal-groups. -/
theorem evalPoint_zero (G : FormalGroup A) (x : F.Points L) :
    (zeroHom F G).evalPoint L x = 0 := by
  have h : MvPowerSeries.eval₂ (RingHom.id (Valued.integer L)) (fun _ ↦ x.val)
      (PowerSeries.map (algebraMap A (Valued.integer L)) (zeroHom F G).toPowerSeries) = 0 := by
    rw [show (zeroHom F G).toPowerSeries = 0 from rfl, map_zero, ← MvPolynomial.coe_zero,
      MvPowerSeries.eval₂_coe, MvPolynomial.eval₂_zero]
  unfold Hom.evalPoint
  dsimp only
  split_ifs with hy
  · exact IdealPoint.ext h
  · exact absurd (h ▸ Ideal.zero_mem _) hy

/-- `V(X)` is the identity of sequences: `T(id) = id`, `V(id) = id`.
Catalogue: ht-con-isogeny-of-formal-groups. -/
theorem tateMap_id (x : ℕ → F.Points L) : (Hom.id F).tateMap L x = x :=
  funext fun n ↦ evalPoint_id F (x n)

/-- `V(0)` sends every sequence to the zero sequence.
Catalogue: ht-con-isogeny-of-formal-groups. -/
theorem tateMap_zero (G : FormalGroup A) (x : ℕ → F.Points L) :
    (zeroHom F G).tateMap L x = 0 :=
  funext fun n ↦ evalPoint_zero F G (x n)

/-- `id_* T(F) = T(F)` (the lattice of the identity isogeny is `T(F)`, not `V(F)`).
Catalogue: ht-con-isogeny-of-formal-groups. -/
theorem tateImage_id : (Hom.id F).tateImage L p = F.tateModuleLimit L p := by
  simp only [Hom.tateImage, funext (tateMap_id F), Set.image_id']

open MvPowerSeries.WithPiTopology in
/-- `0 +_F 0 = 0` in `A(L)` (the constant coefficient of `F` is `0`). -/
theorem evalAdd_zero_zero : F.evalAdd (0 : Valued.integer L) 0 = 0 := by
  classical
  have h0 : (![0, 0] : Fin 2 → Valued.integer L) = 0 := by ext i; fin_cases i <;> rfl
  have hc : MvPowerSeries.constantCoeff (F.map (algebraMap A (Valued.integer L))).toPowerSeries
      = 0 := (F.map _).zero_constantCoeff
  have hg (q : MvPolynomial (Fin 2) (Valued.integer L)) :
      MvPowerSeries.constantCoeff (q : MvPowerSeries (Fin 2) (Valued.integer L)) =
        MvPolynomial.eval₂ (RingHom.id _) 0 q := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    rfl
  rw [FormalGroup.evalAdd, h0, MvPowerSeries.eval₂]
  split_ifs with H
  · rw [← hg, H.choose_spec, hc]
  · rw [MvPolynomial.toMvPowerSeries_isDenseInducing.extend_unique hg
      (continuous_constantCoeff _), hc]

/-- The zero sequence lies in `T(F)`. -/
theorem zero_mem_tateModuleLimit : (0 : ℕ → F.Points L) ∈ F.tateModuleLimit L p := by
  refine ⟨rfl, fun _ ↦ ?_⟩
  change F.nsmulEval (0 : Valued.integer L) p = 0
  induction p with
  | zero => rfl
  | succ k ih => rw [FormalGroup.nsmulEval, ih, evalAdd_zero_zero]

/-- `0_* T(F) = 0`: the image of `T(F)` under the zero homomorphism is the zero sequence alone
(not `T(G)`).
Catalogue: ht-con-isogeny-of-formal-groups. -/
theorem tateImage_zero (G : FormalGroup A) : (zeroHom F G).tateImage L p = {0} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ?_)
  · rintro _ ⟨x, -, rfl⟩
    exact tateMap_zero F G x
  · exact ⟨0, zero_mem_tateModuleLimit F p, tateMap_zero F G 0⟩

end Topology

section Absolute

/-- `1 / 2` is not integral over `ℤ` in a field of characteristic `0`. -/
theorem not_isIntegral_half (Ω : Type*) [Field Ω] [CharZero Ω] : ¬ IsIntegral ℤ (1 / 2 : Ω) := by
  intro h
  have h' : IsIntegral ℤ ((algebraMap ℚ Ω).toIntAlgHom (1 / 2 : ℚ)) := by
    simpa only [RingHom.toIntAlgHom_apply, one_div, map_inv₀, map_ofNat] using h
  rw [isIntegral_algHom_iff _ (algebraMap ℚ Ω).injective] at h'
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  have h2 : ((2 * y : ℤ) : ℚ) = 1 := by
    rw [Int.cast_mul, show ((y : ℤ) : ℚ) = 1 / 2 from hy]
    norm_num
  have : 2 * y = 1 := by exact_mod_cast h2
  omega

variable {B : Type*} [CommRing B] (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra B Ω]
  [FaithfulSMul B Ω]

/-- `END(Ĝ_a) ∋ cX` for every `c ∈ Ω` integral over `B` (e.g. `c = i` over `B = ℤ`), while
`End_B(Ĝ_a)` has jacobians in `B` only.
Catalogue: ht-def-absolute-endomorphism-ring-end-f-x-y. -/
theorem absoluteEnd_Ga_jacobian (c : Ω) (hc : IsIntegral B c) :
    ∃ α : (𝔾ₐ (R := B)).AbsoluteEnd Ω, ((α.jacobian : integralClosure B Ω) : Ω) = c :=
  ⟨gaScalar _ ⟨c, hc⟩, by rw [gaScalar_jacobian]⟩

/-- In characteristic `0`, `(1/2)X ∉ END(Ĝ_a)` over `ℤ`: no `α ∈ END(Ĝ_a)` has jacobian `1/2`
(`END(F)` lies over the integers, not over `Ω`).
Catalogue: ht-def-absolute-endomorphism-ring-end-f-x-y. -/
theorem absoluteEnd_Ga_not_jacobian_half [CharZero Ω] :
    ¬ ∃ α : (𝔾ₐ (R := ℤ)).AbsoluteEnd Ω, (α.jacobian : Ω) = 1 / 2 := by
  rintro ⟨α, h⟩
  exact not_isIntegral_half Ω (h ▸ α.jacobian.2)

variable {A : Type*} [CommRing A] [Algebra A B] [Algebra A Ω] [IsScalarTower A B Ω]

/-- `cX` and `dX` commute under substitution. -/
theorem smul_X_subst_comm {S : Type*} [CommRing S] (c d : S) :
    (c • PowerSeries.X : PowerSeries S).subst (d • PowerSeries.X : PowerSeries S) =
      (d • PowerSeries.X : PowerSeries S).subst (c • PowerSeries.X : PowerSeries S) := by
  rw [PowerSeries.subst_smul (PowerSeries.HasSubst.smul_X' d),
    PowerSeries.subst_X (PowerSeries.HasSubst.smul_X' d),
    PowerSeries.subst_smul (PowerSeries.HasSubst.smul_X' c),
    PowerSeries.subst_X (PowerSeries.HasSubst.smul_X' c), smul_comm]

/-- For a formal `A`-module `M` over `B` and `a ∈ A`, `[a]_M ∈ END(M)` (its series over the
integral closure) with jacobian `a`.
Catalogue: ht-def-absolute-endomorphism-ring-end-f-x-y. -/
theorem formalAModule_absoluteEnd_smul (M : FormalAModule A B) (a : A) :
    ∃ α : M.AbsoluteEnd Ω, α.toPowerSeries =
        PowerSeries.map (algebraMap B (integralClosure B Ω)) (M.smul a) ∧
      (α.toHom.jacobian : Ω) = algebraMap A Ω a := by
  refine ⟨FormalAModule.smulHom _ a, rfl, ?_⟩
  change ((PowerSeries.coeff 1 (PowerSeries.map (algebraMap B (integralClosure B Ω))
    (M.smul a)) : integralClosure B Ω) : Ω) = _
  rw [PowerSeries.coeff_map, M.coeff_one_smul]
  exact (IsScalarTower.algebraMap_apply A B Ω a).symm

/-- For the additive formal `A`-module `Ĝ_a` (`[a](X) = aX`) over `B`, `END(Ĝ_a) ∋ cX` for every
`c ∈ Ω` integral over `B`, while `A-End_B(Ĝ_a)` has jacobians in `B` only.
Catalogue: ht-def-absolute-endomorphism-ring-end-f-x-y. -/
theorem formalAModule_absoluteEnd_additive_jacobian (c : Ω) (hc : IsIntegral B c) :
    ∃ α : (FormalAModule.additive A B).AbsoluteEnd Ω, (α.toHom.jacobian : Ω) = c := by
  refine ⟨⟨gaScalar (algebraMap B (integralClosure B Ω)) ⟨c, hc⟩, fun a ↦ ?_⟩, ?_⟩
  · change ((⟨c, hc⟩ : integralClosure B Ω) • PowerSeries.X : PowerSeries _).subst
        (PowerSeries.map (algebraMap B (integralClosure B Ω))
          (algebraMap A B a • PowerSeries.X)) =
      (PowerSeries.map (algebraMap B (integralClosure B Ω))
        (algebraMap A B a • PowerSeries.X)).subst
          ((⟨c, hc⟩ : integralClosure B Ω) • PowerSeries.X : PowerSeries _)
    rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C, PowerSeries.map_X,
      ← PowerSeries.smul_eq_C_mul]
    exact smul_X_subst_comm _ _
  · change (((gaScalar (algebraMap B (integralClosure B Ω)) ⟨c, hc⟩).jacobian :
      integralClosure B Ω) : Ω) = c
    rw [gaScalar_jacobian]

/-- In characteristic `0`, `(1/2)X ∉ END` of the additive formal `ℤ`-module over `ℤ`: `END`
lies over the integral closure of `B`, not over `Ω`.
Catalogue: ht-def-absolute-endomorphism-ring-end-f-x-y. -/
theorem formalAModule_absoluteEnd_additive_not_jacobian_half [CharZero Ω] :
    ¬ ∃ α : (FormalAModule.additive ℤ ℤ).AbsoluteEnd Ω, (α.toHom.jacobian : Ω) = 1 / 2 := by
  rintro ⟨α, h⟩
  exact not_isIntegral_half Ω (h ▸ α.toHom.jacobian.2)

end Absolute

end FormalGroup.TateEndSanity
