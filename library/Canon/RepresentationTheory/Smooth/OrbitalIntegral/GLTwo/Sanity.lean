import Canon.RepresentationTheory.Smooth.OrbitalIntegral.GLTwo
import Canon.NT.Witnesses.RepresentationTheory.Smooth.OrbitalIntegral.GLTwo
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.HeckeRing.Defs
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Topology.Instances.ZMod

noncomputable section

open MeasureTheory Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

namespace OrbitalIntegral.GLTwoSanity

/-- In a Lie algebra with zero bracket over an infinite field every element is regular. -/
theorem isRegular_of_lie_eq_zero {K L : Type*} [Field K] [Infinite K] [LieRing L]
    [LieAlgebra K L] [Module.Finite K L] (h : ∀ x y : L, ⁅x, y⁆ = 0) (x : L) :
    LieAlgebra.IsRegular K x := by
  have htop : ∀ y : L, LieSubalgebra.engel K y = ⊤ := fun y =>
    eq_top_iff.2 fun z _ => (LieSubalgebra.mem_engel_iff K y z).2 ⟨1, by
      rw [pow_one, LieAlgebra.ad_apply, h]⟩
  obtain ⟨x₀, h₀⟩ := LieAlgebra.exists_isRegular K L
  rw [LieAlgebra.isRegular_iff_finrank_engel_eq_rank] at h₀ ⊢
  rw [htop x, ← h₀, htop x₀]

/-- The bracket of the commutative ring `ℚ` is zero. -/
theorem rat_lie_eq_zero (x y : ℚ) : ⁅x, y⁆ = 0 := by
  rw [Ring.lie_def, mul_comm, sub_self]

/-- `E₁₁ = diag(1, 0)` in `𝔤𝔩₂(ℚ)`. -/
def e11 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]

/-- `E₁₂` in `𝔤𝔩₂(ℚ)`. -/
def e12 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- `⁅E₁₁, E₁₂⁆ = E₁₂`. -/
theorem lie_e11_e12 : ⁅e11, e12⁆ = e12 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e11, e12, Ring.lie_def]

/-- The rank of `𝔤𝔩₂(ℚ)` is less than its dimension `4`: `E₁₂` is outside the Engel subalgebra
of `E₁₁`. -/
theorem rank_gl2_lt : LieAlgebra.rank ℚ (Matrix (Fin 2) (Fin 2) ℚ) < 4 := by
  have hpow : ∀ n : ℕ, ((LieAlgebra.ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) e11) ^ n) e12 = e12 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply, lie_e11_e12]
  have hne : (LieSubalgebra.engel ℚ e11).toSubmodule ≠ ⊤ := by
    rw [Ne, LieSubalgebra.toSubmodule_eq_top]
    intro htop
    have hmem : e12 ∈ LieSubalgebra.engel ℚ e11 := htop ▸ LieSubalgebra.mem_top e12
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℚ e11 e12).1 hmem
    rw [hpow] at hn
    have h01 := congrFun (congrFun hn 0) 1
    simp [e12] at h01
  have hlt : Module.finrank ℚ (LieSubalgebra.engel ℚ e11) < 4 := by
    have h := Submodule.finrank_lt hne
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at h
    exact h
  exact (LieAlgebra.rank_le_finrank_engel ℚ e11).trans_lt hlt

/-- `0` is not regular in `𝔤𝔩₂(ℚ)`. -/
theorem not_isRegular_zero_gl2 : ¬ LieAlgebra.IsRegular ℚ (0 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [LieAlgebra.isRegular_iff_finrank_engel_eq_rank, LieSubalgebra.engel_zero]
  intro h
  have h4 : Module.finrank ℚ (⊤ : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)) = 4 := by
    change Module.finrank ℚ (⊤ : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).toSubmodule = 4
    rw [LieSubalgebra.top_toSubmodule, finrank_top, Module.finrank_matrix]
    simp
  have := rank_gl2_lt
  omega

/-- `d(a v₀) = 0` for `a ∈ A`. -/
theorem distToApartment_smul_treeBase {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] {a : GL (Fin 2) F} (ha : a ∈ BruhatTits.diagonalTorus F) :
    BruhatTits.distToApartment O F (a • BruhatTits.treeBase O F) = 0 := by
  apply Nat.le_zero.mp
  unfold BruhatTits.distToApartment
  refine (ciInf_le' _ ⟨a, ha⟩).trans_eq ?_
  change BruhatTits.treeDist O F (a • BruhatTits.treeBase O F) (a • BruhatTits.treeBase O F) = 0
  rw [BruhatTits.treeDist, SimpleGraph.dist_self]

/-- The centre fixes the base vertex. -/
theorem center_smul_treeBase {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {z : GL (Fin 2) F} (hz : z ∈ Subgroup.center (GL (Fin 2) F)) :
    z • BruhatTits.treeBase O F = BruhatTits.treeBase O F := by
  change (QuotientGroup.mk (z * 1) : BruhatTits.TreeVertex O F) = QuotientGroup.mk 1
  rw [QuotientGroup.eq, mul_one, mul_one, inv_mem_iff]
  exact Subgroup.mem_sup_right hz

/-- The representative of the trivial right coset `H · 1` lies in `H`. -/
theorem out_mk_one_mem {G : Type*} [Group G] (H : Subgroup G) :
    (Quotient.out (Quotient.mk (QuotientGroup.rightRel H) (1 : G))) ∈ H := by
  have h := Quotient.mk_out (s := QuotientGroup.rightRel H) (1 : G)
  rw [QuotientGroup.rightRel_apply, one_mul] at h
  simpa using inv_mem h

/-- The constant `1` on `GL₂(𝔽₂)` lies in `H = C_c^∞(GL₂(𝔽₂)//GL₂(𝔽₂))` (a finite group). -/
def oneH : (BruhatTits.integralGL2 (ZMod 2) (ZMod 2)).sphericalHeckeAlgebra ℂ :=
  ⟨1, ⟨HasCompactSupport.of_compactSpace _, ⊤, by rw [Subgroup.coe_top]; exact isOpen_univ,
    fun _ _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The identity character of `⊤ ≤ ℂˣ`. -/
def topChar : ContinuousMonoidHom (⊤ : Subgroup ℂˣ) ℂˣ :=
  { toMonoidHom := (⊤ : Subgroup ℂˣ).subtype, continuous_toFun := continuous_subtype_val }

/-- `diag(x) ∈ GL₁(ℚ)`. -/
def diag1 (x : ℚˣ) : GL (Fin 1) ℚ :=
  Units.map (diagonalRingHom (Fin 1) ℚ).toMonoidHom (MulEquiv.piUnits.symm fun _ => x)

/-- The uniformiser `2` of `ℤ_(2)`, as a unit of `ℚ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- The point `X₀ = diag(2, 0)` of `Lie(A) ⊆ 𝔤𝔩₂(ℚ)`. -/
def X₀ : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![2, 0]

instance instMeasurableSpaceGL2 : MeasurableSpace (GL (Fin 2) ℚ) := ⊤

instance instMeasurableSpaceM2 : MeasurableSpace (Matrix (Fin 2) (Fin 2) ℚ) := ⊤

instance : DiscreteMeasurableSpace (Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance : DiscreteMeasurableSpace (Quotient (QuotientGroup.rightRel
    (BruhatTits.diagonalTorus ℚ))) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance : DiscreteMeasurableSpace (Quotient (QuotientGroup.rightRel
    (Subgroup.center (GL (Fin 2) ℚ)))) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance : DiscreteMeasurableSpace (↥(Subgroup.center (GL (Fin 2) ℚ)) ⧸
    (Subgroup.center (GL (Fin 2) ℚ)).subgroupOf (Subgroup.center (GL (Fin 2) ℚ))) :=
  ⟨fun s => ⟨Subtype.val '' (QuotientGroup.mk ⁻¹' s), MeasurableSpace.measurableSet_top,
    Subtype.val_injective.preimage_image _⟩⟩

instance instMeasurableSpaceGL2F2 : MeasurableSpace (GL (Fin 2) (ZMod 2)) := ⊤

instance : DiscreteMeasurableSpace (Quotient (QuotientGroup.rightRel
    (Subgroup.centralizer {SpecialLinearGroup.mapGL (ZMod 2) ModularGroup.T}))) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `X₀` lies in the Lie span of the diagonal matrices. -/
theorem X₀_mem : X₀ ∈ LieSubalgebra.lieSpan ℚ _ (Set.range (diagonal : (Fin 2 → ℚ) → _)) :=
  LieSubalgebra.subset_lieSpan ⟨_, rfl⟩

/-- `Ad(g) Y = g Y g⁻¹` on `𝔤𝔩₂(ℚ)`, a Lie automorphism. -/
def conjAd (g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ ≃ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ :=
  (MulSemiringAction.toAlgEquiv ℚ (Matrix (Fin 2) (Fin 2) ℚ) (ConjAct.toConjAct g)).toLieEquiv

/-- `Ad(g) (Ad(h) Y) = Ad(gh) Y`. -/
theorem conjAd_conjAd (g h : GL (Fin 2) ℚ) (Y : Matrix (Fin 2) (Fin 2) ℚ) :
    conjAd g (conjAd h Y) = conjAd (g * h) Y := by
  change ConjAct.toConjAct g • ConjAct.toConjAct h • Y = ConjAct.toConjAct (g * h) • Y
  rw [smul_smul, map_mul]

/-- `Ad(1) Y = Y`. -/
theorem conjAd_one (Y : Matrix (Fin 2) (Fin 2) ℚ) : conjAd 1 Y = Y := by
  change ConjAct.toConjAct (1 : GL (Fin 2) ℚ) • Y = Y
  rw [map_one, one_smul]

/-- The diagonal Cartan subalgebra `𝔞 ⊆ 𝔤𝔩₂(ℚ)`. -/
def diagSub : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {z | z 0 1 = 0 ∧ z 1 0 = 0}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    exact ⟨by simp [ha1], by simp [ha2]⟩
  lie_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩ <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]

/-- `u = [[1, 1], [0, 1]] ∈ GL₂(ℚ)`, with inverse `[[1, -1], [0, 1]]`. -/
def uGL : GL (Fin 2) ℚ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by rw [mul_fin_two, one_fin_two]; norm_num,
    by rw [mul_fin_two, one_fin_two]; norm_num⟩

/-- `ad(e x)ⁿ z = e (ad(x)ⁿ (e⁻¹ z))` for a Lie automorphism `e`. -/
theorem ad_pow_lieEquiv {L : Type*} [LieRing L] [LieAlgebra ℚ L] (e : L ≃ₗ⁅ℚ⁆ L) (x z : L)
    (n : ℕ) :
    ((LieAlgebra.ad ℚ L (e x)) ^ n) z = e (((LieAlgebra.ad ℚ L x) ^ n) (e.symm z)) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, ← e.apply_symm_apply z,
      ← LieEquiv.map_lie, e.symm_apply_apply, ih, pow_succ, Module.End.mul_apply,
      LieAlgebra.ad_apply, e.symm_apply_apply]

/-- A Lie automorphism carries the Engel subalgebra of `x` onto that of `e x`. -/
theorem finrank_engel_lieEquiv {L : Type*} [LieRing L] [LieAlgebra ℚ L] [Module.Finite ℚ L]
    (e : L ≃ₗ⁅ℚ⁆ L) (x : L) :
    Module.finrank ℚ (LieSubalgebra.engel ℚ (e x)) =
      Module.finrank ℚ (LieSubalgebra.engel ℚ x) := by
  have h : (LieSubalgebra.engel ℚ (e x)).toSubmodule =
      (LieSubalgebra.engel ℚ x).toSubmodule.map (e.toLinearEquiv : L →ₗ[ℚ] L) := by
    ext z
    simp only [LieSubalgebra.mem_toSubmodule, Submodule.mem_map, LieSubalgebra.mem_engel_iff,
      ad_pow_lieEquiv]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨e.symm z, ⟨n, ?_⟩, by simp⟩
      simpa using congrArg e.symm hn
    · rintro ⟨w, ⟨n, hn⟩, rfl⟩
      refine ⟨n, ?_⟩
      simp [hn]
  change Module.finrank ℚ (LieSubalgebra.engel ℚ (e x)).toSubmodule =
    Module.finrank ℚ (LieSubalgebra.engel ℚ x).toSubmodule
  rw [h, LinearEquiv.finrank_map_eq]

/-- Regularity is invariant under Lie automorphisms. -/
theorem isRegular_lieEquiv {L : Type*} [LieRing L] [LieAlgebra ℚ L] [Module.Finite ℚ L]
    (e : L ≃ₗ⁅ℚ⁆ L) (x : L) : LieAlgebra.IsRegular ℚ (e x) ↔ LieAlgebra.IsRegular ℚ x := by
  rw [LieAlgebra.isRegular_iff_finrank_engel_eq_rank,
    LieAlgebra.isRegular_iff_finrank_engel_eq_rank, finrank_engel_lieEquiv]

/-- `dim 𝔤𝔩₂(ℚ) = 4`. -/
theorem finrank_top_gl2 :
    Module.finrank ℚ (⊤ : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)) = 4 := by
  change Module.finrank ℚ (⊤ : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).toSubmodule = 4
  rw [LieSubalgebra.top_toSubmodule, finrank_top, Module.finrank_matrix]
  simp

/-- Every Engel subalgebra of `𝔤𝔩₂(ℚ)` has dimension at least `2`: it contains `1` and `x`. -/
theorem two_le_finrank_engel (x : Matrix (Fin 2) (Fin 2) ℚ) :
    2 ≤ Module.finrank ℚ (LieSubalgebra.engel ℚ x) := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ LieSubalgebra.engel ℚ x :=
    (LieSubalgebra.mem_engel_iff ℚ x 1).2 ⟨1, by simp [Ring.lie_def]⟩
  have hx := LieSubalgebra.self_mem_engel ℚ x
  by_cases hsc : ∃ c : ℚ, x = c • (1 : Matrix (Fin 2) (Fin 2) ℚ)
  · obtain ⟨c, rfl⟩ := hsc
    have htop : LieSubalgebra.engel ℚ (c • (1 : Matrix (Fin 2) (Fin 2) ℚ)) = ⊤ :=
      eq_top_iff.2 fun z _ => (LieSubalgebra.mem_engel_iff ℚ _ z).2 ⟨1, by simp [Ring.lie_def]⟩
    rw [htop, finrank_top_gl2]
    omega
  · have hli : LinearIndependent ℚ
        ![(⟨1, h1⟩ : LieSubalgebra.engel ℚ x), (⟨x, hx⟩ : LieSubalgebra.engel ℚ x)] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have hst' : s • (1 : Matrix (Fin 2) (Fin 2) ℚ) + t • x = 0 := congrArg Subtype.val hst
      by_cases ht : t = 0
      · subst ht
        refine ⟨?_, rfl⟩
        have h00 := congrFun (congrFun hst' 0) 0
        simpa using h00
      · have h2 : t • x = -s • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
          rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add, add_comm]
          exact hst'
        refine absurd ⟨-s / t, ?_⟩ hsc
        calc x = t⁻¹ • (t • x) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = (-s / t) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
            rw [h2, smul_smul, div_eq_inv_mul]
    simpa using hli.fintype_card_le_finrank

/-- The Engel subalgebra of `E₁₁` is diagonal, of dimension at most `2`. -/
theorem finrank_engel_e11_le : Module.finrank ℚ (LieSubalgebra.engel ℚ e11) ≤ 2 := by
  have hpow : ∀ (n : ℕ) (z : Matrix (Fin 2) (Fin 2) ℚ),
      ((LieAlgebra.ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) e11) ^ (n + 1)) z =
        !![0, z 0 1; (-1) ^ (n + 1) * z 1 0, 0] := by
    intro n
    induction n with
    | zero =>
      intro z
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [e11, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    | succ n ih =>
      intro z
      rw [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e11, Ring.lie_def, pow_succ]
  have hle : (LieSubalgebra.engel ℚ e11).toSubmodule ≤
      LinearMap.range (Matrix.diagonalLinearMap (Fin 2) ℚ ℚ) := by
    intro z hz
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℚ e11 z).1 hz
    have h01 : z 0 1 = 0 ∧ z 1 0 = 0 := by
      cases n with
      | zero =>
        simp only [pow_zero, Module.End.one_apply] at hn
        simp [hn]
      | succ n =>
        rw [hpow] at hn
        have a := congrFun (congrFun hn 0) 1
        have b := congrFun (congrFun hn 1) 0
        simp at a b
        exact ⟨a, b⟩
    refine ⟨fun i => z i i, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h01.1, h01.2]
  change Module.finrank ℚ (LieSubalgebra.engel ℚ e11).toSubmodule ≤ 2
  refine (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le _).trans ?_)
  simp

/-- `rank 𝔤𝔩₂(ℚ) = 2`. -/
theorem rank_gl2 : LieAlgebra.rank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 2 := by
  obtain ⟨x₀, h₀⟩ := LieAlgebra.exists_isRegular ℚ (Matrix (Fin 2) (Fin 2) ℚ)
  rw [LieAlgebra.isRegular_iff_finrank_engel_eq_rank] at h₀
  have := two_le_finrank_engel x₀
  have := (LieAlgebra.rank_le_finrank_engel ℚ e11).trans finrank_engel_e11_le
  omega

/-- `E₁₁ = diag(1, 0)` is regular in `𝔤𝔩₂(ℚ)`. -/
theorem isRegular_e11 : LieAlgebra.IsRegular ℚ e11 := by
  rw [LieAlgebra.isRegular_iff_finrank_engel_eq_rank, rank_gl2]
  have := two_le_finrank_engel e11
  have := finrank_engel_e11_le
  omega

/-- `g ↦ KgK`, the double coset of `g` in Mathlib's `HeckeCoset ⊤ K K`. -/
def heckeCosetMk {G : Type*} [Group G] (K : Subgroup G) (g : G) :
    HeckeCoset (⊤ : Submonoid G) K K :=
  HeckeCoset.mk K K (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid G))

/-- `KgK = KhK` iff `h = agb` with `a, b ∈ K`. -/
theorem heckeCosetMk_eq_iff {G : Type*} [Group G] (K : Subgroup G) (g h : G) :
    heckeCosetMk K g = heckeCosetMk K h ↔ ∃ a ∈ K, ∃ b ∈ K, h = a * g * b :=
  Quotient.eq.trans DoubleCoset.rel_iff

/-- A double coset is the double coset of its representative. -/
theorem heckeCosetMk_out {G : Type*} [Group G] (K : Subgroup G)
    (D : HeckeCoset (⊤ : Submonoid G) K K) : heckeCosetMk K (D.out : G) = D :=
  Quotient.out_eq D

/-- For `K` open, `g ↦ KgK` is locally constant: `gK` is an open neighbourhood of `g` in `KgK`. -/
theorem isLocallyConstant_heckeCosetMk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (hKo : IsOpen (K : Set G)) :
    IsLocallyConstant (heckeCosetMk K) := by
  refine IsLocallyConstant.iff_isOpen_fiber.2 fun D => isOpen_iff_forall_mem_open.2 fun x hx => ?_
  refine ⟨{y | x⁻¹ * y ∈ K}, fun y hy => ?_, hKo.preimage (continuous_const.mul continuous_id),
    by simp [one_mem]⟩
  refine (Eq.trans ?_ hx : heckeCosetMk K y = D)
  exact ((heckeCosetMk_eq_iff K x y).2 ⟨1, one_mem _, x⁻¹ * y, hy, by group⟩).symm

/-- For `K` compact open, every double coset `KgK` is compact (it is `K · {g} · K`). -/
theorem isCompact_heckeCosetMk_fiber {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (D : HeckeCoset (⊤ : Submonoid G) K K) :
    IsCompact (heckeCosetMk K ⁻¹' {D}) := by
  refine IsCompact.of_isClosed_subset ((hKc.mul (isCompact_singleton (x := (D.out : G)))).mul hKc)
    ((isLocallyConstant_heckeCosetMk K hKo).isClosed_fiber D) fun g hg => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    (heckeCosetMk_eq_iff K (D.out : G) g).1 ((heckeCosetMk_out K D).trans hg.symm)
  exact Set.mul_mem_mul (Set.mul_mem_mul ha rfl) hb

/-- `0 ∉ t_reg` for `t = 𝔤𝔩₂(ℚ)`: `0` is not regular. -/
theorem zero_not_mem_regularLocus_top :
    (0 : Matrix (Fin 2) (Fin 2) ℚ) ∉
      (⊤ : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).regularLocus ℚ :=
  fun h => not_isRegular_zero_gl2 h.2

/-- In the abelian Lie algebra `ℚ`, `t_reg = t` (every element is regular, `0` included). -/
theorem regularLocus_eq_of_abelian (t : LieSubalgebra ℚ ℚ) : t.regularLocus ℚ = t :=
  Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, isRegular_of_lie_eq_zero rat_lie_eq_zero x⟩⟩

/-- With `GL₂(ℚ)` acting on `𝔤𝔩₂(ℚ)` by `Ad` and `t = 𝔞` diagonal, the whole `Ad`-orbit of the
regular `E₁₁ = diag(1, 0)` lies in `𝔤^𝔞_rs`: `Ad(g⁻¹)` carries `Ad(g) E₁₁` back into `𝔞_reg`. -/
theorem conjAd_e11_mem_conjugateRegularLocus_diag (g : GL (Fin 2) ℚ) :
    conjAd g e11 ∈ diagSub.conjugateRegularLocus ℚ conjAd := by
  refine ⟨(isRegular_lieEquiv _ _).2 isRegular_e11, g⁻¹, ?_⟩
  rw [conjAd_conjAd, inv_mul_cancel, conjAd_one]
  exact ⟨⟨rfl, rfl⟩, isRegular_e11⟩

/-- `Y₀ = Ad(u) E₁₁ = [[1, -1], [0, 0]]` lies in `𝔤^𝔞_rs` (by `Ad`) but not in `𝔞`: membership
needs the conjugation. -/
theorem conjAd_u_e11_mem_conjugateRegularLocus_diag :
    conjAd uGL e11 ∈ diagSub.conjugateRegularLocus ℚ conjAd ∧ conjAd uGL e11 ∉ diagSub := by
  refine ⟨⟨(isRegular_lieEquiv _ _).2 isRegular_e11, uGL⁻¹, ?_⟩, fun h => ?_⟩
  · rw [conjAd_conjAd, inv_mul_cancel, conjAd_one]
    exact ⟨⟨rfl, rfl⟩, isRegular_e11⟩
  have h01 : (!![1, 1; 0, 1] * e11 * !![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := h.1
  simp [e11] at h01

/-- Exclusion: for `t = 0` in `𝔤𝔩₂(ℚ)`, `t_reg = ∅` (`0` is not regular), so `𝔤^T_rs = ∅` although
`𝔤_rs` is not empty. -/
theorem conjugateRegularLocus_bot_gl2 :
    (⊥ : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).conjugateRegularLocus ℚ conjAd = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun Y ⟨_, g, hg, hreg⟩ => ?_
  rw [LieSubalgebra.mem_bot] at hg
  exact not_isRegular_zero_gl2 (hg ▸ hreg)

/-- A descent exists from `T_G = ℂˣ` to `T = T_G`, for `Θ(g) = g/2` and `Δ = 2`: the coefficients
are carried unchanged. -/
theorem nonempty_discreteSeriesCharacterDescent :
    Nonempty (DiscreteSeriesCharacterDescent (Set.univ : Set ℂˣ) ⊤ ⊤ (fun _ => 2) (fun _ => 2)
      (fun (_ : Unit) (g : ℂˣ) => (g : ℂ) / 2)) := ⟨{
  ellipticCoeff := fun _ => Finsupp.single topChar 1
  elliptic_formula := fun _ t _ => by
    rw [Finsupp.sum_single_index (by simp)]
    change (2 : ℂ) * (((t : ℂˣ) : ℂ) / 2) = ((1 : ℤ) : ℂ) * ((t : ℂˣ) : ℂ)
    push_cast; ring
  descend := fun c _ => c
  isLocallyConstant_descend := fun _ => IsLocallyConstant.const _
  formula := fun _ t _ => by
    rw [Finsupp.sum_single_index (by simp)]
    change (2 : ℂ) * (((t : ℂˣ) : ℂ) / 2) = ((1 : ℤ) : ℂ) * ((t : ℂˣ) : ℂ)
    push_cast; ring }⟩

open NT.Witnesses.RepresentationTheory.Smooth.OrbitalIntegral.GLTwo in
/-- Harish-Chandra's descent for the discrete series `D_k^±` (`k ≥ 2`) of `SL₂(ℝ)`, from the
compact torus `SO(2)` to the split torus `{diag(x, x⁻¹)}`. The elliptic data are
`Δ_{T_G} Θ_k^± = ∓ e^{± i(k-1)θ}`. The algorithm sends `e^{imθ}` to `-sgn(m)` times
`sgn(x)^{|m|+1} |x|^{∓|m|}` on the chamber `|x| ≷ 1`, giving
`|x - x⁻¹| Θ_k^±(diag(x, x⁻¹)) = sgn(x)^k min(|x|, |x|⁻¹)^{k-1}`. The data and lemmas are those of
the witness file `Canon.NT.Witnesses.RepresentationTheory.Smooth.OrbitalIntegral.GLTwo`.
See more: arthur-intro-trace-formula, p. 159, prose (the algorithm; `SL₂(ℝ)` is its smallest case).
Catalogue: nt-con-harish-chandra-s-algorithm-for-discrete-series-character-val. -/
def sl2Descent : DiscreteSeriesCharacterDescent slRegular rotationTorus splitTorus ellipticDenom
    splitDenom dsCharacter where
  ellipticCoeff := ellipticCoeff
  elliptic_formula p t ht := by
    rw [dsCharacter_rot p t ht, ellipticCoeff, Finsupp.sum_single_index (by simp), zpow_apply,
      Units.val_zpow_eq_zpow_val, rotationChar_apply]
    push_cast
    ring
  descend c t := descendAt (chamber t) c
  isLocallyConstant_descend c := isLocallyConstant_chamber.comp fun b => descendAt b c
  formula p t ht := by
    rw [dsCharacter_split p t ht, descendAt_ellipticCoeff, Finsupp.sum_single_index (by simp),
      chamberChar_apply]
    push_cast
    ring

/-- Harish-Chandra's descent for the discrete series `D_k^±` of `SL₂(ℝ)`, from `SO(2)` to the
split torus `{diag(x, x⁻¹)}`, with the Weyl denominators `2i sin θ` and `|x - x⁻¹|` (see
`sl2Descent` above). `T ≠ T_G` here, unlike the degenerate
`nonempty_discreteSeriesCharacterDescent` above. -/
theorem nonempty_sl2Descent :
    Nonempty (DiscreteSeriesCharacterDescent
      NT.Witnesses.RepresentationTheory.Smooth.OrbitalIntegral.GLTwo.slRegular
      NT.Witnesses.RepresentationTheory.Smooth.OrbitalIntegral.GLTwo.rotationTorus
      NT.Witnesses.RepresentationTheory.Smooth.OrbitalIntegral.GLTwo.splitTorus
      NT.Witnesses.RepresentationTheory.Smooth.OrbitalIntegral.GLTwo.ellipticDenom
      NT.Witnesses.RepresentationTheory.Smooth.OrbitalIntegral.GLTwo.splitDenom
      NT.Witnesses.RepresentationTheory.Smooth.OrbitalIntegral.GLTwo.dsCharacter) :=
  ⟨sl2Descent⟩

/-- Non-instance: on the trivial torus `T_G = T = ⊥ ≤ ℂˣ` with `Δ = 1`, the constant family
`Θ = 1/2` has no descent, because `Δ_{T_G} Θ(1) = 1/2` is not an integer combination of character
values (each is `1` at `1`). -/
theorem isEmpty_descent_half :
    IsEmpty (DiscreteSeriesCharacterDescent (G := ℂˣ) Set.univ ⊥ ⊥ (fun _ => 1) (fun _ => 1)
      (fun (_ : Unit) (_ : ℂˣ) => (1 / 2 : ℂ))) := by
  refine ⟨fun D => ?_⟩
  have h := D.elliptic_formula () 1 (Set.mem_univ _)
  set k : ℤ := (D.ellipticCoeff ()).sum fun _ n => n with hk
  have h2 : (1 / 2 : ℂ) = (k : ℂ) := by
    rw [hk, Finsupp.sum, Int.cast_sum]
    simpa [Finsupp.sum] using h
  have h3 : ((1 : ℤ) : ℂ) = ((2 * k : ℤ) : ℂ) := by
    push_cast
    rw [← h2]
    norm_num
  have h4 : (1 : ℤ) = 2 * k := Int.cast_injective h3
  omega

/-- The values on `T_reg` are determined by the elliptic coefficients: two characters with the same
Harish-Chandra coefficients on `T_G` have the same `Δ_T Θ` on `T_reg`. -/
theorem descent_determined {G : Type*} [Group G] [TopologicalSpace G] {Greg : Set G}
    {TG T : Subgroup G} {ΔG : TG → ℂ} {ΔT : T → ℂ} {ι : Type*} {Θ : ι → G → ℂ}
    (D : DiscreteSeriesCharacterDescent Greg TG T ΔG ΔT Θ) (i j : ι)
    (hij : D.ellipticCoeff i = D.ellipticCoeff j) (t : T) (ht : (t : G) ∈ Greg) :
    ΔT t * Θ i t = ΔT t * Θ j t := by
  rw [D.formula i t ht, D.formula j t ht, hij]

/-- The constant function `1` lies in `T^⊤` for the group of order `2`. -/
theorem one_mem_abstractHeckeAlgebra :
    (1 : Multiplicative (ZMod 2) → ℤ) ∈
      (⊤ : Subgroup (Multiplicative (ZMod 2))).abstractHeckeAlgebra :=
  ⟨⟨HasCompactSupport.of_compactSpace _, ⊤, by rw [Subgroup.coe_top]; exact isOpen_univ,
    fun _ _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The delta function at `1` is not `⊤`-bi-invariant, so it is not in `T^⊤`. -/
theorem single_not_mem_abstractHeckeAlgebra :
    (Pi.single 1 1 : Multiplicative (ZMod 2) → ℤ) ∉
      (⊤ : Subgroup (Multiplicative (ZMod 2))).abstractHeckeAlgebra := by
  rintro ⟨-, hl, -⟩
  have h := hl (Multiplicative.ofAdd 1) trivial 1
  rw [mul_one, Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h
  exact absurd h (by decide)

/-- For `K` compact open in a topological group `G`, `T^S = ℤ[G//K]` is `ℤ`-linearly the module of
Mathlib's abstract Hecke ring `HeckeRing ⊤ K ℤ = (HeckeCoset ⊤ K K →₀ ℤ)` of the Hecke pair
`(G, K)`: `f ↦ (KgK ↦ f g)`, with inverse `φ ↦ (g ↦ φ(KgK))`. A compactly supported function
constant on the open double cosets has finite support in `K\G/K`, and a finite union of double
cosets `K g K` is compact and clopen. -/
def abstractHeckeAlgebraEquivHeckeRing {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) :
    K.abstractHeckeAlgebra ≃ₗ[ℤ] HeckeRing (⊤ : Submonoid G) K ℤ :=
  AddEquiv.toIntLinearEquiv
  { toFun f := HeckeCosetModule.of (Finsupp.ofSupportFinite (fun D => f.1 (D.out : G)) (by
      obtain ⟨t, ht⟩ := f.2.1.1.elim_finite_subcover (fun D => heckeCosetMk K ⁻¹' {D})
        (fun D => (isLocallyConstant_heckeCosetMk K hKo).isOpen_fiber D)
        fun g _ => Set.mem_iUnion.2 ⟨_, rfl⟩
      refine t.finite_toSet.subset fun D hD => ?_
      obtain ⟨D', hD', hg⟩ := Set.mem_iUnion₂.1 (ht (subset_tsupport _ hD))
      rw [Set.mem_preimage, heckeCosetMk_out, Set.mem_singleton_iff] at hg
      exact hg ▸ hD'))
    invFun φ := ⟨fun g => φ (heckeCosetMk K g), by
      refine ⟨⟨HasCompactSupport.intro'
          (φ.support.finite_toSet.isCompact_biUnion fun D _ =>
            isCompact_heckeCosetMk_fiber K hKo hKc D)
          (φ.support.finite_toSet.isClosed_biUnion fun D _ =>
            (isLocallyConstant_heckeCosetMk K hKo).isClosed_fiber D) fun g hg => ?_,
          K, hKo, fun g k hk => congrArg φ ((heckeCosetMk_eq_iff K g _).2
            ⟨1, one_mem _, k, hk, by group⟩).symm⟩,
        fun k hk g => congrArg φ ((heckeCosetMk_eq_iff K g _).2
          ⟨k, hk, 1, one_mem _, by group⟩).symm,
        fun k hk g => congrArg φ ((heckeCosetMk_eq_iff K g _).2
          ⟨1, one_mem _, k, hk, by group⟩).symm⟩
      by_contra h
      exact hg (Set.mem_biUnion (Finsupp.mem_support_iff.2 h) rfl)⟩
    left_inv f := Subtype.ext (funext fun g => by
      obtain ⟨a, ha, b, hb, hab⟩ :=
        (heckeCosetMk_eq_iff K _ g).1 (heckeCosetMk_out K (heckeCosetMk K g))
      change f.1 _ = f.1 g
      conv_rhs => rw [hab]
      rw [f.2.2.2 b hb, f.2.2.1 a ha])
    right_inv φ := HeckeCosetModule.ext fun D => congrArg φ (heckeCosetMk_out K D)
    map_add' _ _ := HeckeCosetModule.ext fun _ => rfl }

/-- Agreement with Mathlib: for `K` compact open in a topological group `G`, `T^S` is `ℤ`-linearly
equivalent to the module of Mathlib's abstract Hecke ring `HeckeRing ⊤ K ℤ` of the Hecke pair
`(G, K)` (Shimura, Ch. 3). No `IsHeckeTriple ⊤ K K` instance is needed: compact-openness alone
gives the finiteness. Catches a carrier that is not the finitely supported functions on `K\G/K`:
one dropping bi-invariance or compact support, or one with other coefficients.
Catalogue: nt-def-abstract-hecke-algebra. -/
theorem abstractHeckeAlgebra_agreement {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) :
    Nonempty (K.abstractHeckeAlgebra ≃ₗ[ℤ] HeckeRing (⊤ : Submonoid G) K ℤ) :=
  ⟨abstractHeckeAlgebraEquivHeckeRing K hKo hKc⟩

/-- `1_{(1)}(diag(2)) = 1` for `GL₁(ℚ)`, `O = ℤ`, `ϖ = 2`. -/
theorem dominantCosetIndicator_diag_two :
    GeneralLinearGroup.dominantCosetIndicator ℤ two (fun _ : Fin 1 => 1) (diag1 two) = 1 := by
  unfold GeneralLinearGroup.dominantCosetIndicator doubleCosetIndicator
  simp only [zpow_one]
  exact Set.indicator_of_mem (DoubleCoset.mem_doubleCoset_self _ _ _) _

/-- `1_{(1)}(1) = 0` for `GL₁(ℚ)`, `O = ℤ`, `ϖ = 2`: `1 ∉ GL₁(ℤ) · 2 · GL₁(ℤ)`. -/
theorem dominantCosetIndicator_one :
    GeneralLinearGroup.dominantCosetIndicator ℤ two (fun _ : Fin 1 => 1) 1 = 0 := by
  unfold GeneralLinearGroup.dominantCosetIndicator doubleCosetIndicator
  refine Set.indicator_of_notMem ?_ _
  rw [DoubleCoset.mem_doubleCoset]
  rintro ⟨x, ⟨x', rfl⟩, y, ⟨y', rfl⟩, h⟩
  have hd := congrArg (fun g : GL (Fin 1) ℚ => (g : Matrix (Fin 1) (Fin 1) ℚ) 0 0) h
  simp [Matrix.mul_apply, two] at hd
  have hz : (1 : ℤ) = x' 0 0 * 2 * y' 0 0 := by exact_mod_cast hd
  have h2 : (2 : ℤ) ∣ 1 := ⟨x' 0 0 * y' 0 0, by rw [hz]; ring⟩
  omega

/-- For `n = 0`, `1_λ` is identically `1` (`GL₀` is trivial). -/
theorem dominantCosetIndicator_fin_zero (ϖ : ℚˣ) (μ : Fin 0 → ℤ) (g : GL (Fin 0) ℚ) :
    GeneralLinearGroup.dominantCosetIndicator ℤ ϖ μ g = 1 := by
  unfold GeneralLinearGroup.dominantCosetIndicator doubleCosetIndicator
  have hg : g = Units.map (diagonalRingHom (Fin 0) ℚ).toMonoidHom
      (MulEquiv.piUnits.symm fun i => ϖ ^ μ i) := Units.ext (Subsingleton.elim _ _)
  rw [hg]
  exact Set.indicator_of_mem (DoubleCoset.mem_doubleCoset_self _ _ _) _

/-- `L₀(1) = 1` on `GL₂(𝔽₂)` (`f₀ = 1_K` is the constant `1` here, `K = G`). -/
theorem sphericalL0_one : GeneralLinearGroup.sphericalL0 (ZMod 2) (ZMod 2) oneH = 1 :=
  rfl

/-- `L₀(f_m) = 0` for `m > 0` over `ℤ_p ⊆ ℚ_p`, `f_m = 1_{K diag(ϖ^m, 1) K}` with `‖ϖ‖ < 1`
(the source's formula for `L₀`, nt-ex-formula-for-l-0), for any proof that `f_m ∈ H`: `1 ∉ f_m`'s
double coset, since `‖det‖` is `‖ϖ‖^m < 1` there and `1` at `1`. -/
theorem sphericalL0_dominantCosetIndicator_eq_zero (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 0 < m)
    (ϖ : ℚ_[p]ˣ) (hϖ : ‖(ϖ : ℚ_[p])‖ < 1)
    (hf : GeneralLinearGroup.dominantCosetIndicator ℤ_[p] ϖ ![(m : ℤ), 0] ∈
      (BruhatTits.integralGL2 ℤ_[p] ℚ_[p]).sphericalHeckeAlgebra ℂ) :
    GeneralLinearGroup.sphericalL0 ℤ_[p] ℚ_[p] ⟨_, hf⟩ = 0 := by
  change GeneralLinearGroup.dominantCosetIndicator ℤ_[p] ϖ ![(m : ℤ), 0] 1 = 0
  unfold GeneralLinearGroup.dominantCosetIndicator doubleCosetIndicator
  refine Set.indicator_of_notMem ?_ _
  rw [DoubleCoset.mem_doubleCoset]
  rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, h⟩
  have hd := congrArg (fun g : GL (Fin 2) ℚ_[p] => ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖) h
  have hK : ∀ z : GL (Fin 2) ℤ_[p], ‖((GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) z :
      GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ ≤ 1 := fun z => by
    change ‖((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (z : Matrix (Fin 2) (Fin 2) ℤ_[p])).det‖ ≤ 1
    rw [← RingHom.map_det]
    exact PadicInt.norm_le_one _
  simp only [Units.val_one, det_one, norm_one, Units.val_mul, det_mul, norm_mul] at hd
  have hdiag : ‖((Units.map (diagonalRingHom (Fin 2) ℚ_[p]).toMonoidHom
      (MulEquiv.piUnits.symm fun i => ϖ ^ (![(m : ℤ), 0] : Fin 2 → ℤ) i) : GL (Fin 2) ℚ_[p]) :
        Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = ‖(ϖ : ℚ_[p])‖ ^ m := by
    simp [Units.coe_map, det_diagonal, Fin.prod_univ_two]
  rw [hdiag] at hd
  have hlt : ‖(ϖ : ℚ_[p])‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg _) hϖ hm.ne'
  have hle := mul_le_mul (mul_le_mul (hK x) (le_refl (‖(ϖ : ℚ_[p])‖ ^ m)) (by positivity)
    zero_le_one) (hK y) (norm_nonneg _) (by positivity)
  rw [one_mul, mul_one] at hle
  linarith

/-- `L₁` against the unit mass at an arbitrary coset `G_u g` is `f(g⁻¹ug)`: the orbit point of the
coset, not `f(u)` nor `f(g)`. -/
theorem sphericalL1_dirac_mk {O F : Type*} [CommRing O] [Field F] [TopologicalSpace F]
    [Algebra O F] [MeasurableSpace (GL (Fin 2) F)]
    [MeasurableSingletonClass (Quotient (QuotientGroup.rightRel
      (Subgroup.centralizer {SpecialLinearGroup.mapGL F ModularGroup.T})))]
    (f : (BruhatTits.integralGL2 O F).sphericalHeckeAlgebra ℂ) (g : GL (Fin 2) F) :
    GeneralLinearGroup.sphericalL1 O F (Measure.dirac (Quotient.mk _ g)) f =
      (f : GL (Fin 2) F → ℂ) (g⁻¹ * SpecialLinearGroup.mapGL F ModularGroup.T * g) := by
  rw [GeneralLinearGroup.sphericalL1, MeasureTheory.orbitalIntegral, integral_dirac]
  rfl

/-- `L₀` is `LinearMap.proj 1` on the example. -/
theorem sphericalL0_eq_proj : GeneralLinearGroup.sphericalL0 (ZMod 2) (ZMod 2) oneH =
    LinearMap.proj (R := ℂ) (φ := fun _ : GL (Fin 2) (ZMod 2) => ℂ) 1
      (1 : GL (Fin 2) (ZMod 2) → ℂ) :=
  rfl

/-- `L₁(1) = 2` on `GL₂(𝔽₂)` for `dġ` of mass `2` at the trivial coset (`L₁(1) = vol(G_u\G)`). -/
theorem sphericalL1_one : GeneralLinearGroup.sphericalL1 (ZMod 2) (ZMod 2)
    ((2 : ENNReal) • Measure.dirac (Quotient.mk _ 1)) oneH = 2 := by
  rw [GeneralLinearGroup.sphericalL1, MeasureTheory.orbitalIntegral, integral_smul_measure,
    integral_dirac]
  change (2 : ENNReal).toReal • (1 : ℂ) = 2
  norm_num

/-- `f(g⁻¹ug)` depends only on the coset `G_u g`. -/
theorem sphericalL1_integrand_indep {F : Type*} [Field F] (f : GL (Fin 2) F → ℂ)
    (g g' : GL (Fin 2) F) (h : Quotient.mk (QuotientGroup.rightRel (Subgroup.centralizer
      {SpecialLinearGroup.mapGL F ModularGroup.T})) g = Quotient.mk _ g') :
    f (g⁻¹ * SpecialLinearGroup.mapGL F ModularGroup.T * g) =
      f (g'⁻¹ * SpecialLinearGroup.mapGL F ModularGroup.T * g') := by
  set u := SpecialLinearGroup.mapGL F ModularGroup.T
  have hc : g' * g⁻¹ ∈ Subgroup.centralizer {u} :=
    QuotientGroup.rightRel_apply.1 (Quotient.exact h)
  have hcu : u * (g' * g⁻¹) = g' * g⁻¹ * u :=
    Subgroup.mem_centralizer_iff.1 hc u (Set.mem_singleton u)
  congr 1
  calc g⁻¹ * u * g = g'⁻¹ * (g' * g⁻¹ * u) * g := by group
    _ = g'⁻¹ * (u * (g' * g⁻¹)) * g := by rw [hcu]
    _ = g'⁻¹ * u * g' := by group

/-- For `Spec` of a ring map, G-unramified is formally unramified and of finite presentation. -/
theorem isGUnramified_Spec_map_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    AlgebraicGeometry.IsGUnramified (AlgebraicGeometry.Spec.map φ) ↔
      φ.hom.FormallyUnramified ∧ φ.hom.FinitePresentation := by
  rw [AlgebraicGeometry.IsGUnramified,
    AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.FormallyUnramified),
    AlgebraicGeometry.HasRingHomProperty.Spec_iff
      (P := @AlgebraicGeometry.LocallyOfFinitePresentation)]

/-- `𝔸¹_ℤ → Spec ℤ` is not G-unramified: `Ω_{ℤ[X]/ℤ} ≅ ℤ[X] ≠ 0`. -/
theorem not_isGUnramified_polynomial : ¬ AlgebraicGeometry.IsGUnramified
    (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))) := by
  rw [isGUnramified_Spec_map_iff, CommRingCat.hom_ofHom, RingHom.formallyUnramified_algebraMap]
  rintro ⟨h, -⟩
  have := h.subsingleton_kaehlerDifferential
  exact not_subsingleton (Polynomial ℤ)
    ((KaehlerDifferential.polynomialEquiv ℤ).symm.toEquiv.subsingleton)

open CategoryTheory in
/-- Degenerate case: the identity of every scheme `X` is G-unramified (formally unramified and
locally of finite presentation).
Catalogue: nt-not-g-unramified-terminology. -/
theorem isGUnramified_id (X : AlgebraicGeometry.Scheme.{u}) :
    AlgebraicGeometry.IsGUnramified (𝟙 X) :=
  ⟨inferInstance, inferInstance⟩

/-- `ṽ_A(a, b; D) = 2D + 1` for `a, b ∈ A` (`a v₀, b v₀` lie on the apartment). -/
theorem simplifiedWeightFactorTorus_of_mem {a b : GL (Fin 2) ℚ}
    (ha : a ∈ BruhatTits.diagonalTorus ℚ) (hb : b ∈ BruhatTits.diagonalTorus ℚ) (D : ℝ) :
    BruhatTits.simplifiedWeightFactorTorus ℤ ℚ a b D = 2 * D + 1 := by
  rw [BruhatTits.simplifiedWeightFactorTorus, distToApartment_smul_treeBase ha,
    distToApartment_smul_treeBase hb]
  push_cast; ring

/-- `ṽ_A(1, 1; 3) = 7`. -/
theorem simplifiedWeightFactorTorus_one_one_three :
    BruhatTits.simplifiedWeightFactorTorus ℤ ℚ 1 1 3 = 7 := by
  rw [simplifiedWeightFactorTorus_of_mem (one_mem _) (one_mem _)]
  norm_num

/-- `ṽ_A` is affine in `D` with slope `2`. -/
theorem simplifiedWeightFactorTorus_add_one (h g : GL (Fin 2) ℚ) (D : ℝ) :
    BruhatTits.simplifiedWeightFactorTorus ℤ ℚ h g (D + 1) =
      BruhatTits.simplifiedWeightFactorTorus ℤ ℚ h g D + 2 := by
  unfold BruhatTits.simplifiedWeightFactorTorus
  ring

/-- `ṽ_A(h, g; D) ≤ 2D + 1 = ṽ_A(1, 1; D)`. -/
theorem simplifiedWeightFactorTorus_le (h g : GL (Fin 2) ℚ) (D : ℝ) :
    BruhatTits.simplifiedWeightFactorTorus ℤ ℚ h g D ≤ 2 * D + 1 := by
  unfold BruhatTits.simplifiedWeightFactorTorus
  have h1 := Nat.cast_nonneg (α := ℝ)
    (BruhatTits.distToApartment ℤ ℚ (g • BruhatTits.treeBase ℤ ℚ))
  have h2 := Nat.cast_nonneg (α := ℝ)
    (BruhatTits.distToApartment ℤ ℚ (h • BruhatTits.treeBase ℤ ℚ))
  linarith

/-- `ṽ_G(1, 1; D) = u_G(1, 1; D)` for `dȧ` the unit mass on `A_G/A_G`. -/
theorem simplifiedWeightFactorGroup_eq_weightFactor (D : ℕ) :
    BruhatTits.simplifiedWeightFactorGroup (1 : GL (Fin 2) ℚ) 1 D =
      BruhatTits.weightFactor ℤ ℚ (Subgroup.center _) (Measure.dirac 1) D 1 1 := by
  rw [BruhatTits.weightFactor, integral_dirac, BruhatTits.truncationFunction,
    Set.indicator_of_mem]
  · rfl
  · change BruhatTits.treeDist ℤ ℚ ((1⁻¹ * _ * 1 : GL (Fin 2) ℚ) • BruhatTits.treeBase ℤ ℚ)
      (BruhatTits.treeBase ℤ ℚ) ≤ D
    have hz := (Quotient.out (1 : ↥(Subgroup.center (GL (Fin 2) ℚ)) ⧸
      (Subgroup.center (GL (Fin 2) ℚ)).subgroupOf (Subgroup.center (GL (Fin 2) ℚ)))).2
    rw [inv_one, one_mul, mul_one, center_smul_treeBase hz, BruhatTits.treeDist,
      SimpleGraph.dist_self]
    exact Nat.zero_le _

/-- The split term alone (no elliptic tori, `f₁ = f₂ = 1`, unit masses at `X₀` and at `A·1`):
`J^D = ½ |D(X₀)| (2D + 1)`. -/
theorem modifiedKernelPairing_split (D : ℝ) :
    BruhatTits.modifiedKernelPairing ℤ (F := ℚ) (ι := Empty) (fun e => e.elim)
      (Measure.dirac X₀) (fun e => e.elim) (Measure.dirac (Quotient.mk _ 1)) 0
      (fun _ => 1) (fun _ => 1) D =
      (1 / 2 : ℂ) * ‖LieAlgebra.weylDiscriminant ℚ X₀‖ * (2 * D + 1) := by
  classical
  rw [BruhatTits.modifiedKernelPairing, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    setIntegral_dirac]
  split_ifs with hX
  · rw [integral_dirac, integral_dirac,
      simplifiedWeightFactorTorus_of_mem (out_mk_one_mem _) (out_mk_one_mem _)]
    push_cast; ring
  · have h0 : LieAlgebra.weylDiscriminant ℚ X₀ = 0 := by
      by_contra h
      exact hX ⟨X₀_mem, (LieAlgebra.isRegular_def ℚ X₀).2 h⟩
    simp [h0]

/-- The elliptic term alone (one torus `𝔱 = 𝔤𝔩₂`, `f₁ = f₂ = 1`, unit masses at `X₀` and at
`A_G·1`, no split term): `J^D = ½ |D(X₀)|`, independent of `D`. -/
theorem modifiedKernelPairing_elliptic (D : ℝ) :
    BruhatTits.modifiedKernelPairing ℤ (F := ℚ) (ι := Unit) (fun _ => ⊤) 0
      (fun _ => Measure.dirac X₀) 0 (Measure.dirac (Quotient.mk _ 1))
      (fun _ => 1) (fun _ => 1) D = (1 / 2 : ℂ) * ‖LieAlgebra.weylDiscriminant ℚ X₀‖ := by
  classical
  rw [BruhatTits.modifiedKernelPairing, Measure.restrict_zero, integral_zero_measure, mul_zero,
    zero_add, Fintype.sum_unique, setIntegral_dirac]
  split_ifs with hX
  · rw [integral_dirac, integral_dirac]
    change (1 / 2 : ℂ) * ((‖LieAlgebra.weylDiscriminant ℚ X₀‖ : ℂ) * (1 * 1 * ((1 : ℝ) : ℂ))) = _
    push_cast; ring
  · have h0 : LieAlgebra.weylDiscriminant ℚ X₀ = 0 := by
      by_contra h
      exact hX ⟨LieSubalgebra.mem_top X₀, (LieAlgebra.isRegular_def ℚ X₀).2 h⟩
    simp [h0]

end OrbitalIntegral.GLTwoSanity
