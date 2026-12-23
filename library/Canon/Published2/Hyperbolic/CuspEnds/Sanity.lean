/-
Tests for the ends of a complete hyperbolic 3-manifold whose ends are cusps.
-/
import Canon.Hyperbolic.CompactCore.Sanity
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspTorus
import Canon.Lemmas.Links2.Hyperbolic.TorusHalfLine
import Canon.Published2.Hyperbolic.CuspEnds

/-!
# Tests for cusp ends
-/

namespace Published2.Hyperbolic.CuspEndsSanity

open Set Topology
open _root_.Hyperbolic
open _root_.Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- Every complex number is a real combination of two independent ones. -/
theorem exists_eq_mul_add_mul {a b : ℂ} (h : LinearIndependent ℝ ![a, b]) (z : ℂ) :
    ∃ x y : ℝ, z = x * a + y * b := by
  have hz := (basisOfLinearIndependentOfCardEqFinrank h (by simp)).sum_repr z
  rw [Fin.sum_univ_two, coe_basisOfLinearIndependentOfCardEqFinrank] at hz
  exact ⟨_, _, hz.symm⟩

/-- The horoball neighbourhoods of the cusps are cusp ends. -/
theorem exists_isCuspEnds {k : ℕ} {B : S.CuspBasis k}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : B.IsHoroballSystem g) :
    ∃ (a b : Fin k → ℂ) (e : ∀ _ : Fin k, (UnitAddCircle × UnitAddCircle) × Ioi (1 : ℝ) → X),
      IsCuspEnds S g a b e ∧ (∀ i, range (e i) = S.horoballNeighbourhood hg i) ∧
        ∀ i p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
            g i • UpperHalfSpace.shift (a i) p ∧
          (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
            g i • UpperHalfSpace.shift (b i) p := by
  have := S.metrizableSpace
  choose a b hab hm hl using hg.1
  have hinj (i : Fin k) (p q : UpperHalfSpace) (hp : 1 ≤ p.t) (hq : 1 ≤ q.t)
      (h : S.proj (g i • p) = S.proj (g i • q)) :
      ∃ m n : ℤ, q.z = p.z + (m * a i + n * b i) ∧ q.t = p.t := by
    obtain ⟨γ, hγ, hpq⟩ := (hg.proj_eq_proj_iff i ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩).1 h
    obtain ⟨m, n, h⟩ := (mem_closure_pair_iff_of_translation (hm i) (hl i)).1 hγ
    have e := MulAction.injective (g i) ((h p).symm.trans hpq)
    exact ⟨m, n, (congrArg UpperHalfSpace.z e).symm, (congrArg UpperHalfSpace.t e).symm⟩
  choose G hG hrange hform using fun i => exists_isClosedEmbedding_torus_prod_Ici
    (B.meridian i).2 (B.longitude i).2 (hm i) (hl i) (hab i) (hinj i)
  have hcoe (i : Fin k) (x y : ℝ) (t : Ioi (1 : ℝ)) : G i (torusHalfLine ((x, y), t)) =
      S.proj (g i • UpperHalfSpace.mk (x * a i + y * b i) t (one_pos.trans t.2)) := by
    rw [torusHalfLine_coe]
    exact hform i x y _
  have hr (i : Fin k) : range (G i ∘ torusHalfLine) = S.horoballNeighbourhood hg i := by
    ext p
    constructor
    · rintro ⟨⟨⟨x, y⟩, t⟩, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨_, ⟨_, t.2, rfl⟩, (hcoe i x y t).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨x, y, h⟩ := exists_eq_mul_add_mul (hab i) p.z
      refine ⟨((x, y), ⟨p.t, hp⟩), (hcoe i x y _).trans ?_⟩
      exact congrArg (fun p => S.proj (g i • p)) (UpperHalfSpace.ext h.symm rfl)
  have he (i : Fin k) : IsOpenEmbedding (G i ∘ torusHalfLine) :=
    ⟨(hG i).isEmbedding.comp isEmbedding_torusHalfLine, hr i ▸ S.isOpen_horoballNeighbourhood hg i⟩
  refine ⟨a, b, fun i => G i ∘ torusHalfLine, ⟨fun _ => one_pos, hcoe, ?_, ?_⟩, hr,
    fun i p => ⟨hm i p, hl i p⟩⟩
  · refine .of_continuous_injective_isOpenMap (continuous_sigma fun i => (he i).continuous) ?_
      (isOpenMap_sigma.2 fun i => (he i).isOpenMap)
    rintro ⟨i, p⟩ ⟨j, q⟩ hpq
    change (G i ∘ torusHalfLine) p = (G j ∘ torusHalfLine) q at hpq
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hg.disjoint_horoballNeighbourhood hij)
        (hr i ▸ mem_range_self p) (hpq ▸ hr j ▸ mem_range_self q)
    exact congrArg (Sigma.mk i) ((he i).injective hpq)
  · simp only [hr]
    exact hg.isCompact_truncation

/-- The orbit space of a congruence subgroup of the Picard group has six cusp ends. -/
theorem exists_isCuspEnds_picardModel :
    ∃ (g : Fin 6 → Matrix.SpecialLinearGroup (Fin 2) ℂ) (a b : Fin 6 → ℂ)
      (e : ∀ _ : Fin 6, (UnitAddCircle × UnitAddCircle) × Ioi (1 : ℝ) → _),
      IsCuspEnds picardModel g a b e := by
  obtain ⟨B, hB⟩ := exists_isHoroballSystem_picardModel
  obtain ⟨a, b, e, h, -⟩ := exists_isCuspEnds hB
  exact ⟨_, a, b, e, h⟩

variable {ι : Type*} {g : ι → Matrix.SpecialLinearGroup (Fin 2) ℂ} {a b : ι → ℂ} {η : ι → ℝ}
  {e : ∀ i, (UnitAddCircle × UnitAddCircle) × Ioi (η i) → X}

/-- A manifold without ends is compact. -/
theorem isCuspEnds_iff_compactSpace [IsEmpty ι] : IsCuspEnds S g a b e ↔ CompactSpace X := by
  constructor
  · intro h
    have := h.isCompact_compl
    rw [iUnion_of_empty, compl_empty] at this
    exact isCompact_univ_iff.1 this
  · intro _
    refine ⟨isEmptyElim, isEmptyElim, .of_isEmpty _, ?_⟩
    rw [iUnion_of_empty, compl_empty]
    exact isCompact_univ

theorem injective (h : IsCuspEnds S g a b e) (i : ι) : Function.Injective (e i) := fun p q hpq =>
  eq_of_heq (Sigma.mk.inj (h.isOpenEmbedding.injective (a₁ := ⟨i, p⟩) (a₂ := ⟨i, q⟩) hpq)).2

theorem eq_zero_of_coe_mul_eq_zero {x : ℝ} (h : ∀ r : ℝ, ((r * x : ℝ) : UnitAddCircle) = 0) :
    x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 (h (2 * x)⁻¹)
  rw [zsmul_eq_mul, mul_one, mul_inv, mul_assoc, inv_mul_cancel₀ hx, mul_one,
    ← mul_eq_one_iff_eq_inv₀ two_ne_zero] at hn
  have : n * 2 = 1 := by exact_mod_cast hn
  omega

/-- The two translations of an end are independent. -/
theorem linearIndependent (h : IsCuspEnds S g a b e) (i : ι) : LinearIndependent ℝ ![a i, b i] := by
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  obtain ⟨t, ht⟩ := exists_gt (η i)
  have key (r : ℝ) : ((r * x : ℝ) : UnitAddCircle) = 0 ∧ ((r * y : ℝ) : UnitAddCircle) = 0 := by
    have h1 : e i (((r * x : ℝ), (r * y : ℝ)), ⟨t, ht⟩) = e i (((0 : ℝ), (0 : ℝ)), ⟨t, ht⟩) := by
      rw [h.apply_coe, h.apply_coe]
      refine congrArg (fun p => S.proj (g i • p)) (UpperHalfSpace.ext ?_ rfl)
      show ((r * x : ℝ) * a i + (r * y : ℝ) * b i : ℂ) = (0 : ℝ) * a i + (0 : ℝ) * b i
      rw [Complex.real_smul, Complex.real_smul] at hxy
      push_cast
      linear_combination r * hxy
    exact Prod.mk.inj (Prod.mk.inj (injective h i h1)).1
  exact ⟨eq_zero_of_coe_mul_eq_zero fun r => (key r).1,
    eq_zero_of_coe_mul_eq_zero fun r => (key r).2⟩

/-- Every point of the region above the plane of an end comes from the end. -/
theorem exists_eq_proj (h : IsCuspEnds S g a b e) (i : ι) {p : UpperHalfSpace} (hp : η i < p.t) :
    ∃ x y : ℝ, p.z = x * a i + y * b i ∧ S.proj (g i • p) = e i ((x, y), ⟨p.t, hp⟩) := by
  obtain ⟨x, y, hxy⟩ := exists_eq_mul_add_mul (linearIndependent h i) p.z
  refine ⟨x, y, hxy, ?_⟩
  rw [h.apply_coe]
  exact congrArg (fun p => S.proj (g i • p)) (UpperHalfSpace.ext hxy rfl)

/-- The translations along the lattice of an end belong to the group of the manifold. -/
theorem exists_mem_shift (h : IsCuspEnds S g a b e) (i : ι) (m n : ℤ) :
    ∃ γ ∈ S.Γ, ∀ p, γ (g i • p) = g i • UpperHalfSpace.shift (m * a i + n * b i) p := by
  have hγ' (p : UpperHalfSpace) : (moebius (g i) * translation (m * a i + n * b i) *
      (moebius (g i))⁻¹) (g i • p) = g i • UpperHalfSpace.shift (m * a i + n * b i) p :=
    congrArg (fun p => moebius (g i) (translation (m * a i + n * b i) p))
      ((moebius (g i)).symm_apply_apply p)
  generalize moebius (g i) * translation (m * a i + n * b i) * (moebius (g i))⁻¹ = γ' at hγ'
  refine ⟨γ', ?_, hγ'⟩
  have hproj {p : UpperHalfSpace} (hp : η i < p.t) : S.proj (γ' (g i • p)) = S.proj (g i • p) := by
    obtain ⟨x, y, hz, hxy⟩ := exists_eq_proj h i hp
    have hx : ((x + m : ℝ) : UnitAddCircle) = x := by simp
    have hy : ((y + n : ℝ) : UnitAddCircle) = y := by simp
    rw [hγ', hxy, ← hx, ← hy, h.apply_coe]
    refine congrArg (fun p => S.proj (g i • p)) (UpperHalfSpace.ext ?_ rfl)
    show p.z + (m * a i + n * b i) = (x + m : ℝ) * a i + (y + n : ℝ) * b i
    rw [hz]
    push_cast
    ring
  obtain ⟨t, ht⟩ := exists_gt (η i)
  obtain ⟨γ, hγ, hγt⟩ := S.proj_eq_iff_exists_mem.1
    (hproj (p := .mk 0 t ((h.pos i).trans ht)) ht)
  have hon : EqOn (γ * γ') id ((fun p => g i • p) '' {p | η i < p.t}) := by
    refine S.proj_isCoveringMap.eqOn_of_comp_eqOn
      (isPreconnected_image_smul_setOf_lt_t (g i) (h.pos i).le) (γ * γ').continuous.continuousOn
      continuousOn_id ?_ ⟨_, ht, rfl⟩ hγt
    rintro _ ⟨p, hp, rfl⟩
    exact (S.proj_apply_of_mem hγ _).trans (hproj hp)
  have hone : γ * γ' = 1 := eq_one_of_forall_mem_apply_eq_self
    ((moebius (g i)).toHomeomorph.isOpenMap _ (isOpen_lt continuous_const
      (continuous_snd.comp UpperHalfSpace.continuous_coords)))
    ⟨_, .mk 0 t ((h.pos i).trans ht), ht, rfl⟩ hon
  rw [eq_inv_of_mul_eq_one_right hone]
  exact S.Γ.inv_mem hγ

/-- A manifold with `k` cusp ends has a basis of `k` cusps. The meridian and the longitude of a cusp
are the two translations of the end. -/
theorem exists_cuspBasis {k : ℕ} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {a b : Fin k → ℂ} {η : Fin k → ℝ}
    {e : ∀ i, (UnitAddCircle × UnitAddCircle) × Ioi (η i) → X} (h : IsCuspEnds S g a b e) :
    ∃ B : S.CuspBasis k, ∀ i p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
        g i • UpperHalfSpace.shift (a i) p ∧
      (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
        g i • UpperHalfSpace.shift (b i) p := by
  choose m hm hm' using fun i => exists_mem_shift h i 1 0
  choose l hl hl' using fun i => exists_mem_shift h i 0 1
  simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add] at hm' hl'
  obtain ⟨K, hK, hcov⟩ := S.exists_isCompact_subset_proj_image h.isCompact_compl
  refine ⟨⟨fun i => ⟨m i, hm i⟩, fun i => ⟨l i, hl i⟩,
    fun i => g i * dilationMatrix (η i) (h.pos i), fun i => a i / η i, fun i => b i / η i,
    fun i => linearIndependent_pair_div (linearIndependent h i) (h.pos i).ne',
    fun i => apply_mul_dilationMatrix_smul (hm' i) _ _,
    fun i => apply_mul_dilationMatrix_smul (hl' i) _ _, ?_, K, hK, ?_⟩,
    fun i p => ⟨hm' i p, hl' i p⟩⟩
  · intro i j γ hγ hne
    simp only [horoball_mul_dilationMatrix] at hne
    obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, hpq⟩ := hne
    change g j • q = γ (g i • p) at hpq
    obtain ⟨x, y, hz, hxy⟩ := exists_eq_proj h i hp
    obtain ⟨x', y', hz', hxy'⟩ := exists_eq_proj h j hq
    rw [hpq, S.proj_apply_of_mem hγ, hxy] at hxy'
    have e1 := h.isOpenEmbedding.injective (a₁ := ⟨i, _⟩) (a₂ := ⟨j, _⟩) hxy'
    obtain rfl : i = j := congrArg Sigma.fst e1
    have e2 := Prod.mk.inj (injective h i hxy')
    obtain ⟨m', hm''⟩ := (AddCircle.coe_eq_zero_iff 1).1
      (show ((x' - x : ℝ) : UnitAddCircle) = 0 by
        rw [AddCircle.coe_sub, ← (Prod.mk.inj e2.1).1, sub_self])
    obtain ⟨n', hn''⟩ := (AddCircle.coe_eq_zero_iff 1).1
      (show ((y' - y : ℝ) : UnitAddCircle) = 0 by
        rw [AddCircle.coe_sub, ← (Prod.mk.inj e2.1).2, sub_self])
    rw [zsmul_eq_mul, mul_one] at hm'' hn''
    have hfix : γ (g i • p) = (m i ^ m' * l i ^ n') (g i • p) := by
      rw [zpow_mul_zpow_apply_smul (hm' i) (hl' i), ← hpq]
      refine congrArg (g i • ·) (UpperHalfSpace.ext ?_ (congrArg Subtype.val e2.2).symm)
      show q.z = p.z + (m' * a i + n' * b i)
      rw [hz, hz', ← Complex.ofReal_intCast, ← Complex.ofReal_intCast, hm'', hn'']
      push_cast
      ring
    have hone := S.free _ (S.Γ.mul_mem (S.Γ.inv_mem (S.Γ.mul_mem (S.Γ.zpow_mem (hm i) m')
      (S.Γ.zpow_mem (hl i) n'))) hγ) (g i • p)
      ((congrArg _ hfix).trans ((m i ^ m' * l i ^ n').symm_apply_apply _))
    rw [← inv_mul_eq_one.1 hone]
    exact ⟨rfl, mul_mem (zpow_mem (Subgroup.subset_closure (.inl rfl)) _)
      (zpow_mem (Subgroup.subset_closure (.inr rfl)) _)⟩
  · intro p
    simp only [horoball_mul_dilationMatrix]
    by_cases hp : S.proj p ∈ ⋃ i, range (e i)
    · obtain ⟨i, ⟨⟨x, y⟩, t⟩, hx⟩ := mem_iUnion.1 hp
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 (hx.symm.trans (h.apply_coe i x y t))
      exact ⟨γ, hγ, .inr (mem_iUnion.2 ⟨i, _, t.2, hγp.symm⟩)⟩
    · obtain ⟨q, hq, hpq⟩ := hcov hp
      obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hpq.symm
      exact ⟨γ, hγ, .inl hq⟩

end Published2.Hyperbolic.CuspEndsSanity
