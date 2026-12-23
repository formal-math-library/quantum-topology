/-
Tests of the theories of an admissible sequence of roots.
-/
import Canon.Lemmas.Bordism.CollarReparam
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.EmptyFilling
import Canon.Lemmas.WRT.PointStateSpace.MappedFilling
import Canon.Lemmas.WRT.PointStateSpace.TorusPairs
import Canon.Lemmas.WRT.PointStateSpace.Vectors
import Canon.Lemmas.WRT.SO3PairTools
import Canon.Skein.WRT.Asymptotic.Sanity
import Canon.WRT.AdmissibleTQFT
import Canon.WRT.BandedPoints.Sanity
import Canon.WRT.Pair.Sanity
import Canon.WRT.TQFT.Sanity

/-!
# Tests of `Canon.WRT.AdmissibleTQFT`
-/

namespace WRT.AdmissibleTQFTSanity

open scoped Manifold ContDiff

noncomputable section

variable (θ : AdmissibleSequence) (n : ℕ)

/-- The empty 3-manifold of weight `w`, bounded by the empty surface. -/
def emptyManifold (w : ℤ) :
    BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty :=
  ⟨BordismB.emptyBordism _ _, w⟩

/-- The empty surface has a functional on `V_n` with the value `κ ^ w` at `Z_n` of a manifold
without points of weight `w`. -/
theorem exists_linearMap_wrtInvariant :
    ∃ φ : θ.stateSpace n BordismB.ExtendedSurface.empty →ₗ[ℂ] ℂ,
      ∀ (E : BordismB.ExtendedSurface) (_ : IsEmpty E.surface.carrier)
        (M : BordismB.ExtendedBordismB E BordismB.ExtendedSurface.empty)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
        IsEmpty M.toBordismB.carrier →
        φ (θ.wrtInvariant n M L) = kappa (θ.p n) (θ.root n) ^ M.weight := by
  obtain ⟨e, he⟩ := PointStateSpace.exists_linearEquiv_stateSpace
    BordismB.ExtendedSurface.empty (p := θ.p n) (A := θ.root n)
  obtain ⟨φ, hφ⟩ := PointStateSpace.exists_linearMap_mk_of_isEmpty (θ.p n) (θ.root n)
  refine ⟨φ ∘ₗ e.toLinearMap, fun E hE M L hM => ?_⟩
  show φ (e (WRT.StateSpace.mk _ _ M L)) = _
  rw [he E hE M L]
  exact hφ _ hM

/-- The vector of the empty manifold of weight `0` is not zero. -/
theorem wrtInvariant_empty_ne_zero :
    θ.wrtInvariant n (emptyManifold 0) ∅ ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_wrtInvariant θ n
  intro h
  have h0 := hφ _ inferInstance (emptyManifold 0) ∅ BordismB.isEmpty_emptyBordism_carrier
  rw [h, map_zero] at h0
  simp [emptyManifold] at h0

/-- The vectors `Z_n(M, L)` span `V_n(S)`. -/
theorem span_wrtInvariant_eq_top (S : BordismB.ExtendedSurface) :
    Submodule.span ℂ {v | ∃ (E : BordismB.ExtendedSurface) (_ : IsEmpty E.surface.carrier)
      (M : BordismB.ExtendedBordismB E S)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
        v = θ.wrtInvariant n M L} = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction a using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single F c =>
    obtain ⟨⟨E, hE⟩, M, L⟩ := F
    have h : Finsupp.single (⟨⟨E, hE⟩, M, L⟩ : Filling S) c =
        c • Finsupp.single (⟨⟨E, hE⟩, M, L⟩ : Filling S) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hmem : θ.wrtInvariant n M L ∈ Submodule.span ℂ
        {v | ∃ (E : BordismB.ExtendedSurface) (_ : IsEmpty E.surface.carrier)
          (M : BordismB.ExtendedBordismB E S)
          (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
            v = θ.wrtInvariant n M L} := Submodule.subset_span ⟨E, hE, M, L, rfl⟩
    have e : (Submodule.Quotient.mk (p := stateKernel (θ.p n) (θ.root n) S)
        (Finsupp.single (⟨⟨E, hE⟩, M, L⟩ : Filling S) c) : θ.stateSpace n S) =
        c • θ.wrtInvariant n M L :=
      congrArg (Submodule.Quotient.mk (p := stateKernel (θ.p n) (θ.root n) S)) h
    exact e ▸ Submodule.smul_mem _ c hmem

/-- The sequence `θ_n = 1 + 1/2^n` of the source. -/
def powSeq : AdmissibleSequence where
  limit := 1
  shift := 1
  p n := 2 ^ (n + 1)
  even n := even_two.pow_of_ne_zero (by omega)
  strictMono := fun a b h => Nat.pow_lt_pow_right (by norm_num) (by omega)
  den_eq n := by
    have hm : (0 : ℤ) < (2 ^ (n + 1) : ℕ) := by positivity
    have e : (1 : ℚ) + 1 / ((2 ^ (n + 1) : ℕ) : ℚ) =
        (((2 ^ (n + 1) + 1 : ℕ) : ℤ) : ℚ) / (((2 ^ (n + 1) : ℕ) : ℤ) : ℚ) := by
      push_cast; field_simp
    have hc : Nat.Coprime (((2 ^ (n + 1) + 1 : ℕ) : ℤ)).natAbs
        (((2 ^ (n + 1) : ℕ) : ℤ)).natAbs := by
      simp only [Int.natAbs_natCast]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    have := Rat.den_div_eq_of_coprime hm hc
    rw [e]; exact_mod_cast this

/-- At `p = 4`, where `A = exp (5πi/4)`, the framing constant of the theory is `1`. -/
theorem kappa_powSeq_one : kappa (powSeq.p 1) (powSeq.root 1) = 1 := by
  have hA : ((powSeq.root 1 : ℂˣ) : ℂ) ^ 2 = Complex.I := by
    simp only [AdmissibleSequence.root, AdmissibleSequence.theta, Kauffman.expPiIUnit,
      Units.val_mk0, powSeq, ← Complex.exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (Real.pi * Complex.I * (((1 + 1 / ((2 ^ (1 + 1) : ℕ) : ℚ)) : ℚ) : ℝ))
        = 2 * (Real.pi : ℂ) * Complex.I + Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_div_two_mul_I, one_mul]
  have hp : powSeq.p 1 = 4 := rfl
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [kappa, eta, levelColours, hp, if_pos (by decide), colouredStabilizer_range_one, mul_one]
  rw [Units.val_inv_eq_inv_val, inv_pow, hA, Complex.inv_I]
  push_cast [hs]
  field_simp
  ring

/-- In the theory of the source's sequence at `p = 4` every weight gives the empty manifold the
value `1`. -/
theorem exists_linearMap_wrtInvariant_powSeq :
    ∃ φ : powSeq.stateSpace 1 BordismB.ExtendedSurface.empty →ₗ[ℂ] ℂ,
      ∀ w : ℤ, φ (powSeq.wrtInvariant 1 (emptyManifold w) ∅) = 1 := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_wrtInvariant powSeq 1
  refine ⟨φ, fun w => ?_⟩
  rw [hφ _ inferInstance _ ∅ BordismB.isEmpty_emptyBordism_carrier, kappa_powSeq_one, one_zpow]

/-- A map of the cylinder of weight `k` over the empty surface carries the empty manifold of
weight `w` to a vector with the value `κ ^ (w + k)`. -/
theorem apply_cylinder_of_isCobordismMap (w k : ℤ)
    (h : BordismB.ExtendedSurface.empty.surface.orientation.Preserves
      BordismB.ExtendedSurface.empty.surface.orientation (Diffeomorph.refl _ _ _))
    (T : θ.stateSpace n BordismB.ExtendedSurface.empty →ₗ[ℂ]
      θ.stateSpace n BordismB.ExtendedSurface.empty)
    (hT : θ.IsCobordismMap n
      { BordismB.ExtendedBordismB.mappingCylinder (Diffeomorph.refl _ _ _) h with weight := k }
      ∅ T) :
    ∃ φ : θ.stateSpace n BordismB.ExtendedSurface.empty →ₗ[ℂ] ℂ,
      φ (T (θ.wrtInvariant n (emptyManifold w) ∅)) = kappa (θ.p n) (θ.root n) ^ (w + k) := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_wrtInvariant θ n
  obtain ⟨X, j₁, j₂, hX, hw, hXe⟩ :=
    PointStateSpace.exists_isGluing_emptyFilling_mappingCylinder h w k
  refine ⟨φ, ?_⟩
  rw [hT _ inferInstance (emptyManifold w) ∅ X ∅ j₁ j₂ hX
    (Set.ext fun x => (hXe.false x).elim)]
  exact (hφ BordismB.ExtendedSurface.empty inferInstance X ∅ hXe).trans (by rw [hw])

/-- At `p = 2` the constant `η` is zero. -/
theorem eta_powSeq_zero : eta (powSeq.p 0) (powSeq.root 0) = 0 := by
  have hA : ((powSeq.root 0 : ℂˣ) : ℂ) ^ 2 = -1 := by
    simp only [AdmissibleSequence.root, AdmissibleSequence.theta, Kauffman.expPiIUnit,
      Units.val_mk0, powSeq, ← Complex.exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (Real.pi * Complex.I * (((1 + 1 / ((2 ^ (0 + 1) : ℕ) : ℚ)) : ℚ) : ℝ))
        = 2 * (Real.pi : ℂ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  rw [eta, Units.val_inv_eq_inv_val, inv_pow, hA]
  norm_num

/-- Example: at `p = 2` the identity is the map of the cylinder of weight `0` over the empty
surface. -/
theorem isCobordismMap_id :
    powSeq.IsCobordismMap 0
      { BordismB.ExtendedBordismB.mappingCylinder (S' := BordismB.ExtendedSurface.empty)
          (Diffeomorph.refl _ _ _) (BordismB.preserves_refl _) with
        weight := 0 } ∅ LinearMap.id := by
  intro E hE M L X LX j₁ j₂ hg hLX
  have hu : HasUniqueValues (powSeq.p 0) (powSeq.root 0) := HasUniqueValues.of_eta_eq_zero eta_powSeq_zero
  let S := BordismB.ExtendedSurface.empty
  obtain ⟨e, he⟩ := PointStateSpace.exists_linearEquiv_stateSpace S (p := powSeq.p 0) (A := powSeq.root 0)
  apply e.injective
  show e (WRT.StateSpace.mk (powSeq.p 0) (powSeq.root 0) M L) = e (WRT.StateSpace.mk (powSeq.p 0) (powSeq.root 0) X LX)
  rw [he E hE M L, he E hE X LX]
  let F : PointFilling (BandedPoints.empty S) :=
    ⟨⟨E, hE⟩, M, L, (PointStateSpace.isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩
  have hfP : (BandedPoints.empty S).IsCarried (BandedPoints.empty S) (Diffeomorph.refl _ _ _) :=
    ⟨1, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨i₁, i₂, hi, hset⟩ := F.exists_isGluing_mapped (BordismB.preserves_refl _) hfP 0
  have hcyl : IsEmpty (BordismB.cylinder S.surface).carrier :=
    ⟨fun y => BordismB.ExtendedSurface.isEmpty_surface_empty.false
      (BordismB.cylinderDiffeomorph S.surface y).2⟩
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_of_isEmpty _ _ 1
  have hc : F.mappedCorrection (BordismB.preserves_refl _) = 0 := by
    rw [PointFilling.mappedCorrection, Subsingleton.elim (BordismB.pullLagrangian _ _) S.lagrangian]
    exact LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ fun b _ b' _ => by
      rw [Subsingleton.elim b 0, map_zero, LinearMap.zero_apply]
  calc PointStateSpace.mk (powSeq.p 0) (powSeq.root 0) F
      = PointStateSpace.mk (powSeq.p 0) (powSeq.root 0) (F.mapped (BordismB.preserves_refl _) hfP 0) :=
        hu.mk_eq_mk_of_diffeomorph F (X := (F.mapped (BordismB.preserves_refl _) hfP 0).2.1)
          (LX := (F.mapped (BordismB.preserves_refl _) hfP 0).2.2.1)
          (hLX := (F.mapped (BordismB.preserves_refl _) hfP 0).2.2.2)
          (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
          ⟨1, one_pos, fun q _ => (BordismB.ExtendedSurface.isEmpty_surface_empty.false q.2).elim⟩
          (by show F.2.1.weight + 0 - F.mappedCorrection _ = F.2.1.weight; rw [hc]; ring)
          (by show _ = id '' F.2.2.1; rw [Set.image_id]; rfl)
    _ = _ := hu.mk_eq_mk_of_isGluing hi hg hset (by
        rw [hLX]
        refine congrArg (j₁ '' (L : Set M.toBordismB.carrier) ∪ ·) (Set.ext fun x => ?_)
        constructor <;> rintro ⟨y, -, -⟩ <;> exact (hcyl.false y).elim)

/-- Non-instance: the zero map is not the map of the cylinder of weight `0`. -/
theorem not_isCobordismMap_zero :
    ¬ θ.IsCobordismMap n
      { BordismB.ExtendedBordismB.mappingCylinder (S' := BordismB.ExtendedSurface.empty)
          (Diffeomorph.refl _ _ _) (BordismB.preserves_refl _) with
        weight := 0 } ∅ 0 := by
  intro hT
  obtain ⟨φ, hφ⟩ := apply_cylinder_of_isCobordismMap θ n 0 0 _ 0 hT
  simp at hφ

/-- The 3-sphere of weight `n`. -/
abbrev extendedSphere (n : ℤ) :
    BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty where
  toBordismB := BordismB.sphere 2
  weight := n

/-- The value of `A_n ^ 2` of the source's sequence at `p = 4`. -/
theorem root_powSeq_one_sq : ((powSeq.root 1 : ℂˣ) : ℂ) ^ 2 = Complex.I := by
  simp only [AdmissibleSequence.root, AdmissibleSequence.theta, Kauffman.expPiIUnit,
    Units.val_mk0, powSeq, ← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (Real.pi * Complex.I * (((1 + 1 / ((2 ^ (1 + 1) : ℕ) : ℚ)) : ℚ) : ℝ))
      = 2 * (Real.pi : ℂ) * Complex.I + Real.pi / 2 * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_div_two_mul_I, one_mul]

/-- At `p = 2`, where `η = 0`, the 3-sphere has the zero vector. -/
theorem wrtInvariant_sphere_eq_zero :
    powSeq.wrtInvariant 0 (extendedSphere 0) ∅ = 0 :=
  have := BordismB.nonempty_extendedSphere_carrier 0
  TQFTSanity.mk_eq_zero_of_eta_eq_zero _ _ (extendedSphere 0) ∅ eta_powSeq_zero

/-- At `p = 4`, where `η = 1`, the 3-sphere has a non-zero vector. -/
theorem wrtInvariant_sphere_ne_zero :
    powSeq.wrtInvariant 1 (extendedSphere 0) ∅ ≠ 0 :=
  TQFTSanity.mk_extendedSphere_ne_zero _ _ <| by
    rw [show powSeq.p 1 = 4 from rfl, PairSanity.eta_values.2.1 _ root_powSeq_one_sq]
    exact one_ne_zero

/-- The vectors `Z_n` see the framed links in the 3-manifold. -/
theorem exists_wrtInvariant_sphere_ne :
    ∃ Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (extendedSphere 0).toBordismB.carrier,
      powSeq.wrtInvariant 1 (extendedSphere 0) Λ ≠
        powSeq.wrtInvariant 1 (extendedSphere 0) ∅ :=
  TQFTSanity.exists_mk_extendedSphere_ne _ root_powSeq_one_sq

/-- Absolute values: one functional on `V_n` of the empty surface is `1` at the empty manifold
and `κ ^ w η` at the 3-sphere of weight `w`, the values of the invariant `Z_n` of closed manifolds. -/
theorem exists_linearMap_wrtInvariant_empty_sphere (w : ℤ) :
    ∃ φ : θ.stateSpace n BordismB.ExtendedSurface.empty →ₗ[ℂ] ℂ,
      φ (θ.wrtInvariant n (emptyManifold 0) ∅) = 1 ∧
        φ (θ.wrtInvariant n (extendedSphere w) ∅) =
          kappa (θ.p n) (θ.root n) ^ w * eta (θ.p n) (θ.root n) := by
  have hMe : IsEmpty (emptyManifold 0).toBordismB.carrier := BordismB.isEmpty_emptyBordism_carrier
  have : ConnectedSpace (extendedSphere w).toBordismB.carrier :=
    TQFTSanity.connectedSpace_extendedSphere w
  have hp := (PairSanity.isPairValue_sphere (θ.p n) (θ.root n)).overHalfSpace
  rw [Skein.FramedLink.map_empty] at hp
  have hg : IsGluedValue (θ.p n) (θ.root n) (extendedSphere w) ∅ (emptyManifold 0) ∅
      (kappa (θ.p n) (θ.root n) ^ w * eta (θ.p n) (θ.root n)) := by
    simpa only [show (extendedSphere w).weight + (emptyManifold 0).weight = w from add_zero w]
      using IsGluedValue.of_isPairValue_of_isEmpty (M := extendedSphere w) (L := ∅)
        (emptyManifold 0) hp
  have he : IsGluedValue (θ.p n) (θ.root n) (emptyManifold 0) ∅ (emptyManifold 0) ∅ 1 := by
    obtain ⟨X, j₁, j₂, hX⟩ :=
      BordismB.ExtendedBordismB.exists_isGluing (emptyManifold 0) (emptyManifold 0)
    have := TQFTSanity.isEmpty_of_isGluing hX
    exact ⟨X, ∅, j₁, j₂, hX, Set.ext fun x => (this.false x).elim,
      (TQFTSanity.isExtendedValue_iff_of_isEmpty X ∅ _).2
        (by rw [hX.weight_eq_add_of_isEmpty]; simp [emptyManifold])⟩
  have hne : TQFTSanity.filling (emptyManifold 0) ∅ ≠
      TQFTSanity.filling (extendedSphere w) ∅ := fun h => by
    have e := congrArg (fun x : Filling BordismB.ExtendedSurface.empty =>
      IsEmpty x.2.1.toBordismB.carrier) h
    exact (e.mp hMe).false (Classical.choice (this.toNonempty))
  obtain ⟨z, hz, h1, h2⟩ := TQFTSanity.exists_isValueAssignment_eq _ _ (emptyManifold 0) ∅
    (emptyManifold 0) ∅ (extendedSphere w) ∅ he hg fun h => absurd h hne
  obtain ⟨φ, hφ⟩ := TQFTSanity.exists_linearMap_apply_mk _ _ (emptyManifold 0) ∅ z hz
  exact ⟨φ, (hφ _ _ _).trans h1, (hφ _ _ _).trans h2⟩

/-- In the range `k_n = r - 2 ≥ 1` of the source, where `p_n = 2r`: a functional on `V_n` of the
empty surface has the values `η²` and `η² (-A³) ^ m (-A² - A⁻²)` of the surgery formula and the
Kauffman bracket at `Z_n` of the 3-sphere with the empty link and with an unknot of framing `m`,
at the root `A = A_n`, and the second is not zero. -/
theorem exists_linearMap_wrtInvariant_sphere (r : ℕ) (hr : 3 ≤ r) (hn : θ.p n = 2 * r) (m : ℤ) :
    ∃ (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (extendedSphere 0).toBordismB.carrier)
      (φ : θ.stateSpace n BordismB.ExtendedSurface.empty →ₗ[ℂ] ℂ),
      φ (θ.wrtInvariant n (extendedSphere 0) ∅) = eta (2 * r) (θ.root n) ^ 2 ∧
      φ (θ.wrtInvariant n (extendedSphere 0) Λ) = eta (2 * r) (θ.root n) ^ 2 *
        ((((-(θ.root n) ^ 3) ^ m : ℂˣ) : ℂ) *
          (-(θ.root n : ℂ) ^ 2 - (((θ.root n)⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
      φ (θ.wrtInvariant n (extendedSphere 0) Λ) ≠ 0 := by
  have hA : IsPrimitiveRoot (θ.root n : ℂ) (4 * r) := by
    have := AsymptoticSanity.root_isPrimitiveRoot θ n
    rwa [hn, ← mul_assoc] at this
  obtain ⟨Λ, φ, -, -, h1, h2, h3⟩ :=
    TQFTSanity.exists_pairing_mk_extendedSphere r (θ.root n) hr hA 0 0 m
  rw [add_zero, zpow_zero, one_mul] at h1 h2
  unfold AdmissibleSequence.wrtInvariant AdmissibleSequence.stateSpace
  rw [hn]
  exact ⟨Λ, φ, h2, h1, h3⟩

/-! ### The root and the torus -/

/-- The root `A_n` has order exactly `2 p_n`. -/
theorem isPrimitiveRoot_root : IsPrimitiveRoot (θ.root n : ℂ) (2 * θ.p n) :=
  AsymptoticSanity.root_isPrimitiveRoot θ n

/-- The number `-2 cos (2πθ_n (σ + 1))` of the trace formula of the source, for the colour `σ`. -/
def curveValue (σ : ℕ) : ℂ :=
  ((-2 * Real.cos (2 * Real.pi * θ.theta n * (σ + 1)) : ℝ) : ℂ)

/-- In terms of the root, `c_σ = -A_n ^ (2σ + 2) - A_n ^ (-2σ - 2)`. -/
theorem curveValue_eq (σ : ℕ) :
    curveValue θ n σ = -(θ.root n : ℂ) ^ (2 * (σ + 1)) -
      (((θ.root n)⁻¹ : ℂˣ) : ℂ) ^ (2 * (σ + 1)) := by
  rw [Units.val_inv_eq_inv_val, inv_pow, curveValue, AdmissibleSequence.root, Kauffman.expPiIUnit,
    Units.val_mk0, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  push_cast
  rw [Complex.cos]
  ring_nf

/-- The torus: a solid torus, with the empty link and with a band around its core, pairs with the
other solid torus of the 3-sphere, again with the empty link and with a band around its core, to
`η` times the numbers `1`, `c₀`, `c₀` and `c₀ c₁`, up to twist factors, where `c_σ` is the number
`-2 cos (2πθ_n (σ + 1))` by which the trace formula weights a curve at the colour `σ`. -/
theorem exists_pairing_torus :
    ∃ (H : BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.flatTorusExtended)
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) (u v : ℂˣ)
      (φ ψ : θ.stateSpace n BordismB.flatTorusExtended →ₗ[ℂ] ℂ),
      φ (θ.wrtInvariant n H ∅) = eta (θ.p n) (θ.root n) ∧
      φ (θ.wrtInvariant n H K) = eta (θ.p n) (θ.root n) * (u * curveValue θ n 0) ∧
      ψ (θ.wrtInvariant n H ∅) = eta (θ.p n) (θ.root n) * (v * curveValue θ n 0) ∧
      ψ (θ.wrtInvariant n H K) =
        eta (θ.p n) (θ.root n) * (u * curveValue θ n 1 * (v * curveValue θ n 0)) := by
  obtain ⟨H, N, j₁, j₂, L, K, Λ₁, Λ₂, Λ₃, a, b, hG, hne, h₁, h₂, h₃, hp₁, hp₂, hp₃⟩ :=
    exists_torusCores (θ.p n) (θ.root n)
  obtain ⟨X₁, hX₁, hv₁⟩ := BandedPointsSanity.isExtendedValue_sphere_of_isPairValue hp₁
  obtain ⟨X₂, hX₂, hv₂⟩ := BandedPointsSanity.isExtendedValue_sphere_of_isPairValue hp₂
  obtain ⟨X₃, hX₃, hv₃⟩ := BandedPointsSanity.isExtendedValue_sphere_of_isPairValue hp₃
  rw [← hX₁] at h₁
  rw [← hX₂] at h₂
  rw [← hX₃] at h₃
  have h₀ := TQFTSanity.isExtendedValue_extendedSphere (θ.p n) (θ.root n) 0
  rw [zpow_zero, one_mul] at h₀
  have hL : TQFTSanity.filling H ∅ ≠ TQFTSanity.filling H L := fun h => by
    have h' : (∅ : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) = L :=
      eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2
    rw [← h', Skein.FramedLink.coe_empty] at hne
    exact Set.not_nonempty_empty hne
  have key {M : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier} {x y : ℂ}
      (hx : IsGluedValue (θ.p n) (θ.root n) H ∅ N M x)
      (hy : IsGluedValue (θ.p n) (θ.root n) H L N M y) :
      ∃ φ : θ.stateSpace n BordismB.flatTorusExtended →ₗ[ℂ] ℂ,
        φ (θ.wrtInvariant n H ∅) = x ∧ φ (θ.wrtInvariant n H L) = y := by
    obtain ⟨z, hz, e, e'⟩ := TQFTSanity.exists_isValueAssignment_eq _ _ N M H ∅ H L hx hy
      fun h => absurd h hL
    obtain ⟨φ, hφ⟩ := TQFTSanity.exists_linearMap_apply_mk _ _ N M z hz
    exact ⟨φ, (hφ _ _ _).trans e, (hφ _ _ _).trans e'⟩
  obtain ⟨φ, hφ₀, hφ₁⟩ := key (M := ∅)
    ⟨⟨BordismB.sphere 2, 0⟩, ∅, j₁, j₂, hG, by simp [Skein.FramedLink.coe_empty], h₀⟩
    ⟨⟨BordismB.sphere 2, 0⟩, X₁, j₁, j₂, hG, by simp [h₁, Skein.FramedLink.coe_empty], hv₁⟩
  obtain ⟨ψ, hψ₀, hψ₁⟩ := key (M := K)
    ⟨⟨BordismB.sphere 2, 0⟩, X₂, j₁, j₂, hG, by simp [h₂, Skein.FramedLink.coe_empty], hv₂⟩
    ⟨⟨BordismB.sphere 2, 0⟩, X₃, j₁, j₂, hG, h₃, hv₃⟩
  have e₀ : curveValue θ n 0 =
      -(θ.root n : ℂ) ^ 2 - (((θ.root n)⁻¹ : ℂˣ) : ℂ) ^ 2 := curveValue_eq θ n 0
  have e₁ : curveValue θ n 1 =
      -(θ.root n : ℂ) ^ 4 - (((θ.root n)⁻¹ : ℂˣ) : ℂ) ^ 4 := curveValue_eq θ n 1
  rw [e₀, e₁]
  exact ⟨H, L, twistFactor _ 1 ^ a, twistFactor _ 1 ^ b, φ, ψ, hφ₀, hφ₁, hψ₀, hψ₁⟩

/-- From the level `k_n = 1` on, where `p_n ≥ 6`, a solid torus with the empty link and with a band
around its core has independent vectors in the space of the torus. -/
theorem exists_linearIndependent_torus (hn : 6 ≤ θ.p n) :
    ∃ (H : BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.flatTorusExtended)
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
      LinearIndependent ℂ ![θ.wrtInvariant n H ∅, θ.wrtInvariant n H K] := by
  obtain ⟨H, K, u, v, φ, ψ, h₁, h₂, h₃, h₄⟩ := exists_pairing_torus θ n
  refine ⟨H, K, LinearIndependent.pair_iff.2 fun s t hst => ?_⟩
  have hne (k : ℕ) (h0 : k ≠ 0) (h : k ≤ 8) : (θ.root n : ℂ) ^ k ≠ 1 :=
    (isPrimitiveRoot_root θ n).pow_ne_one_of_pos_of_lt h0 (by omega)
  have hA : (θ.root n : ℂ) * (θ.root n : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero _)
  have e₀ := curveValue_eq θ n 0
  have e₁ := curveValue_eq θ n 1
  rw [Units.val_inv_eq_inv_val] at e₀ e₁
  have hη : eta (θ.p n) (θ.root n) ≠ 0 := by
    rw [eta, Units.val_inv_eq_inv_val]
    refine div_ne_zero (fun h => hne 4 (by norm_num) (by norm_num) ?_) (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast (by omega : 0 < θ.p n)))))
    field_simp at h
    linear_combination h
  have h0 : curveValue θ n 0 ≠ 0 := fun h => by
    rw [e₀] at h
    have h4 : (θ.root n : ℂ) ^ 4 = -1 := by
      linear_combination (-(θ.root n : ℂ) ^ 2) * h - ((θ.root n : ℂ) * (θ.root n : ℂ)⁻¹ + 1) * hA
    exact hne 8 (by norm_num) le_rfl (by linear_combination ((θ.root n : ℂ) ^ 4 - 1) * h4)
  have h1 : curveValue θ n 1 ≠ curveValue θ n 0 := fun h => by
    rw [e₀, e₁] at h
    set a : ℂ := (θ.root n : ℂ)
    have h' : (a ^ 2 - 1) * (a ^ 6 - 1) = 0 := by
      linear_combination -a ^ 4 * h + (a ^ 2 * (a * a⁻¹ + 1) -
        ((a * a⁻¹) ^ 3 + (a * a⁻¹) ^ 2 + a * a⁻¹ + 1)) * hA
    exact (mul_eq_zero.1 h').elim (fun h => hne 2 (by norm_num) (by norm_num) (sub_eq_zero.1 h))
      fun h => hne 6 (by norm_num) (by norm_num) (sub_eq_zero.1 h)
  have q₁ := congrArg φ hst
  have q₂ := congrArg ψ hst
  simp only [map_add, map_smul, map_zero, h₁, h₂, h₃, h₄, smul_eq_mul] at q₁ q₂
  have ht : t * (eta (θ.p n) (θ.root n) * u * v * curveValue θ n 0 *
      (curveValue θ n 1 - curveValue θ n 0)) = 0 := by
    linear_combination q₂ - v * curveValue θ n 0 * q₁
  obtain rfl : t = 0 := (mul_eq_zero.1 ht).resolve_right <| mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hη u.ne_zero) v.ne_zero) h0) (sub_ne_zero.2 h1)
  exact ⟨(mul_eq_zero.1 (by linear_combination q₁ : s * eta _ _ = 0)).resolve_right hη, rfl⟩

end

end WRT.AdmissibleTQFTSanity
