import Canon.RepresentationTheory.Lie.AbstractCartan
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

open Module

namespace LieSubalgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Characterisation: each fibre `b/[b,b]` of `H = B/N` is an abelian Lie algebra, so the Cartan
algebra `h` (whose bracket is computed fibrewise) is abelian.
Sanity for: rt-def-abstract-cartan-algebra. -/
theorem isLieAbelian_cartanFibre (b : LieSubalgebra K L) : IsLieAbelian b.CartanFibre := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (LieAlgebra.derivedSeries K b 1) x
  obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (LieAlgebra.derivedSeries K b 1) y
  show LieSubmodule.Quotient.mk ⁅x, y⁆ = 0
  rw [LieSubmodule.Quotient.mk_eq_zero', LieAlgebra.derivedSeries_def,
    LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

end LieSubalgebra

namespace LieAlgebra

variable {K L : Type*} [Field K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]

/-- Degenerate case: in an abelian (hence solvable) Lie algebra `𝔤` the whole of `𝔤` is a Borel
subalgebra.
Sanity for: rt-def-abstract-cartan-algebra. -/
theorem top_mem_borelSubalgebras [IsLieAbelian L] :
    (⊤ : LieSubalgebra K L) ∈ borelSubalgebras K L := by
  show Maximal (fun c : LieSubalgebra K L => IsSolvable c) ⊤
  exact ⟨(inferInstance : IsSolvable (⊤ : LieSubalgebra K L)), fun _ _ _ => le_top⟩

/-- Degenerate case: for an abelian `𝔤` (e.g. `𝔤 = 0`, or a torus) the flag variety is the single
point `𝔤`, every `exp(ad x)` is the identity, and `h → 𝔤/[𝔤,𝔤] = 𝔤` is bijective: `dim h = rank 𝔤`.
Sanity for: rt-def-abstract-cartan-algebra. -/
theorem bijective_abstractCartanToFibre_top [IsLieAbelian L] :
    Function.Bijective (abstractCartanToFibre K L ⟨⊤, top_mem_borelSubalgebras⟩) := by
  have hb : ∀ b : borelSubalgebras K L, b = ⟨⊤, top_mem_borelSubalgebras⟩ := fun b => by
    have hB : Maximal (fun c : LieSubalgebra K L => IsSolvable c) b.1 := b.2
    exact Subtype.ext (top_le_iff.mp (hB.2 (inferInstance : IsSolvable (⊤ : LieSubalgebra K L))
      le_top))
  have hexp : ∀ x : L, expAd K L x = 1 := fun x => by
    have hx : ad K L x = 0 := by ext y; simpa using trivial_lie_zero L L x y
    simp [expAd, hx, Finset.sum_range_succ']
  refine ⟨fun s t hst => Subtype.ext (funext fun b => ?_), fun v => ?_⟩
  · obtain rfl := hb b
    exact hst
  · refine ⟨⟨fun b => cast (congrArg (fun b : borelSubalgebras K L => b.1.CartanFibre)
      (hb b).symm) v, ?_⟩, cast_eq (congrArg (fun b : borelSubalgebras K L => b.1.CartanFibre)
      (hb ⟨⊤, top_mem_borelSubalgebras⟩).symm) v⟩
    intro x _ b b' φ hφ
    obtain rfl := hb b
    obtain rfl := hb b'
    simp only [cast_eq]
    obtain ⟨w, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ v
    rw [LieSubalgebra.cartanFibreMap_mk]
    congr 1
    exact Subtype.ext (by rw [hφ w, hexp]; rfl)

variable [CharZero K] [IsKilling K L] [FiniteDimensional K L]

/-- Characterisation: the abstract root system is symmetric, `Σ = -Σ` (a root system contains the
negative of each root; specialization is linear).
Sanity for: rt-def-cartan-triple-g-specialization-x. -/
theorem neg_mem_abstractRoots {l : Dual K (abstractCartan K L)} (hl : l ∈ abstractRoots K L) :
    -l ∈ abstractRoots K L := by
  obtain ⟨b, c, hc, ht, α, hcb, hs⟩ := hl
  refine ⟨b, c, hc, ht, ⟨-α.1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (LieSubalgebra.isNonZero_coe_root α).neg⟩⟩, hcb,
    fun s y hy h => ?_⟩
  simp [hs s y hy h]

omit [IsKilling K L] in
/-- Characterisation: `Σ⁺ ⊂ Σ`.
Sanity for: rt-def-cartan-triple-g-specialization-x. -/
theorem abstractPositiveRoots_subset : abstractPositiveRoots K L ⊆ abstractRoots K L := by
  rintro l ⟨b, c, hc, ht, α, hcb, -, hs⟩
  exact ⟨b, c, hc, ht, α, hcb, hs⟩

variable (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

omit [IsAlgClosed K] in
/-- Agreement: for the standard Borel `b₀ = p_∅` of a base, every positive root of the base lies in
`R⁺ = {α | 𝔤_α ⊂ [b₀, b₀]}`: the sign convention of `R⁺` is that of the base.
Sanity for: rt-def-root-system-semisimple-lie-algebra. -/
theorem mem_positiveRootsAt_standardParabolic (b : (IsKilling.rootSystem H).Base) {α : H.root}
    (hα : b.IsPos α) : α ∈ IsKilling.positiveRootsAt H (IsKilling.standardParabolic H b ∅) := by
  intro z hz
  obtain ⟨h, hh⟩ : ∃ h : H, α.1 h ≠ 0 := by
    by_contra! H0
    exact LieSubalgebra.isNonZero_coe_root α (funext H0)
  have hzp : z ∈ IsKilling.standardParabolic H b ∅ :=
    LieSubalgebra.subset_lieSpan (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨α, hα, hz⟩)))
  have hhp : (h : L) ∈ IsKilling.standardParabolic H b ∅ :=
    LieSubalgebra.subset_lieSpan (Or.inl (Or.inl h.2))
  have hmem : ⁅(h : L), z⁆ ∈ (IsKilling.standardParabolic H b ∅).derived :=
    LieSubalgebra.subset_lieSpan ⟨h, hhp, z, hzp, rfl⟩
  have e : ⁅(h : L), z⁆ = α.1 h • z := IsKilling.lie_eq_smul_of_mem_rootSpace hz h
  have hz' : z = (α.1 h)⁻¹ • ⁅(h : L), z⁆ := by
    rw [e, smul_smul, inv_mul_cancel₀ hh, one_smul]
  rw [hz']
  exact (IsKilling.standardParabolic H b ∅).derived.smul_mem _ hmem

/-- Characterisation (easy half): when the standard parabolic `p_∅` of a base is Borel, the
specialisation at `(p_∅, H)` of a base-positive root lies in `Σ⁺`.
Sanity for: rt-def-cartan-triple-g-specialization-x. -/
theorem mem_abstractPositiveRoots_of_isPos (bs : (IsKilling.rootSystem H).Base)
    (hB : (IsKilling.standardParabolic H bs ∅).IsBorel) {α : H.root} (hα : bs.IsPos α)
    {l : Dual K (abstractCartan K L)} (hl : IsSpecialization ⟨_, hB⟩ H l (α.1 : Dual K H)) :
    l ∈ abstractPositiveRoots K L :=
  ⟨⟨_, hB⟩, H, inferInstance, inferInstance, α,
    fun _ hx => LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hx)),
    mem_positiveRootsAt_standardParabolic H bs hα, hl⟩

omit [IsAlgClosed K] [CharZero K] in
/-- Non-instance: at `b = c` (abelian, `[c, c] = 0`; not a Borel subalgebra) no root is positive.
Sanity for: rt-def-root-system-semisimple-lie-algebra. -/
theorem positiveRootsAt_self : IsKilling.positiveRootsAt H H = ∅ := by
  ext α
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hα
  obtain ⟨z, hz, hz0⟩ := α.1.exists_ne_zero
  have hbot : H.derived = ⊥ := by
    refine eq_bot_iff.mpr (LieSubalgebra.lieSpan_le.mpr ?_)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (LieSubalgebra.mem_bot _).mpr
      (congrArg Subtype.val (trivial_lie_zero H H ⟨x, hx⟩ ⟨y, hy⟩))
  have hzd : z ∈ H.derived := hα hz
  rw [hbot] at hzd
  exact hz0 ((LieSubalgebra.mem_bot z).mp hzd)

end LieAlgebra

section AbelianComplex

attribute [local instance] LieRing.ofAssociativeRing

namespace LieAlgebra

/-- Degenerate case: the abelian Lie algebra `ℂ` has no roots, so its abstract root system is
empty.
Sanity for: rt-def-cartan-triple-g-specialization-x. -/
theorem abstractRoots_complex : abstractRoots ℂ ℂ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro l ⟨b, c, hc, ht, α, -, -⟩
  apply (Finset.mem_filter.mp α.2).2
  funext x
  have h0 : LieModule.toEnd ℂ c ℂ x = 0 := LinearMap.ext fun m => by
    change ⁅(x : ℂ), m⁆ = 0
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
  exact LieModule.Weight.apply_eq_zero_of_isNilpotent x (h0 ▸ IsNilpotent.zero) _

/-- Degenerate case: the abelian Lie algebra `ℂ` has no positive abstract roots.
Sanity for: rt-def-cartan-triple-g-specialization-x. -/
theorem abstractPositiveRoots_complex : abstractPositiveRoots ℂ ℂ = ∅ :=
  Set.subset_empty_iff.mp (abstractRoots_complex ▸ abstractPositiveRoots_subset)

end LieAlgebra

end AbelianComplex

namespace LieAlgebra.LanglandsDualData

variable {K L L' : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] [LieRing L'] [LieAlgebra K L'] [IsKilling K L'] [FiniteDimensional K L']
  {𝔤 : CartanBase K L} (D : LanglandsDualData K 𝔤 L')

/-- Characterisation: `ň⁻` contains `ǧ_{-α}` for every positive root `α`.
Sanity for: rt-def-langlands-dual-lie-theoretic-data. -/
theorem rootSpace_neg_subset_nilradical {α : D.cartan.root} (hα : D.base.IsPos α) :
    (rootSpace D.cartan (-(α.1 : D.cartan → K)) : Set L') ⊆ D.nilradical (-1) := by
  intro z hz
  exact LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.mpr ⟨α, hα, by simpa using hz⟩)

/-- Characterisation: `b̌⁺` contains `ǧ_α` for every positive root `α`.
Sanity for: rt-def-langlands-dual-lie-theoretic-data. -/
theorem rootSpace_subset_borel_one {α : D.cartan.root} (hα : D.base.IsPos α) :
    (rootSpace D.cartan (α.1 : D.cartan → K) : Set L') ⊆ D.borel 1 := by
  intro z hz
  exact (le_sup_right : D.nilradical 1 ≤ D.borel 1)
    (LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.mpr ⟨α, hα, by simpa using hz⟩))

end LieAlgebra.LanglandsDualData

namespace Module

/-- Half of an `A₁` system: `Φ = {1, -1} ⊂ ℚ`, `s_1 = -id`, is in the Weyl group.
Sanity for: rt-def-weyl-group-4. -/
theorem neg_mem_rootReflectionGroup :
    LinearEquiv.neg ℚ ∈ rootReflectionGroup ℚ ({1, -1} : Set ℚ) := by
  have h : ((2 : ℚ) • LinearMap.id : Dual ℚ ℚ) 1 = 2 := by simp
  refine Subgroup.subset_closure ⟨1, by simp, _, h, ?_, ?_⟩
  · ext v
    simp [reflection_apply, two_mul]
  · rintro v (rfl | rfl) <;> norm_num [reflection_apply]

/-- Characterisation: every element of the Weyl group maps the roots into the roots.
Sanity for: rt-def-weyl-group-4. -/
theorem mapsTo_of_mem_rootReflectionGroup {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {Φ : Set M} {w : M ≃ₗ[K] M} (hw : w ∈ rootReflectionGroup K Φ) : Set.MapsTo w Φ Φ := by
  induction hw using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨α, -, f, h, rfl, hmaps⟩ := hx
    exact hmaps
  | inv_mem x hx =>
    obtain ⟨α, -, f, h, rfl, hmaps⟩ := hx
    rw [reflection_inv]
    exact hmaps
  | one => exact Set.mapsTo_id Φ
  | mul x y _ _ hx hy => exact hx.comp hy

/-- For `A₁` with `Φ⁺ = {1} ⊂ ℚ`, `ρ = 1/2`.
Sanity for: rt-def-weyl-group-4. -/
theorem rootHalfSum_singleton_one : rootHalfSum ℚ ({1} : Set ℚ) = 1 / 2 := by
  norm_num [rootHalfSum]

/-- Degenerate case: the Weyl group of the empty root system is trivial, `W = 1`.
Sanity for: rt-def-weyl-group-4. -/
theorem rootReflectionGroup_empty {K M : Type*} [Field K] [AddCommGroup M] [Module K M] :
    rootReflectionGroup K (∅ : Set M) = ⊥ := by
  rw [rootReflectionGroup, Subgroup.closure_eq_bot_iff]
  rintro w ⟨α, hα, -⟩
  exact absurd hα (Set.notMem_empty α)

/-- Degenerate case: for the empty root system `ρ = 0`.
Sanity for: rt-def-weyl-group-4. -/
theorem rootHalfSum_empty {K M : Type*} [Field K] [AddCommGroup M] [Module K M] :
    rootHalfSum K (∅ : Set M) = 0 := by
  rw [rootHalfSum, finsum_mem_empty, smul_zero]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Evaluation `Sym(V × V × K) → K` at the point `(t₁, t₂, a) ∈ V* × V* × 𝔸¹`. -/
def weightShiftEval (t₁ t₂ : Dual K V) (a : K) : SymmetricAlgebra K (V × V × K) →ₐ[K] K :=
  SymmetricAlgebra.lift (t₁.coprod (t₂.coprod (a • LinearMap.id)))

/-- Characterisation: the point `(0, λ, 1)` (`t₂ = t₁ + 1·λ`) lies on `Γ_λ`.
Sanity for: rt-def-weight-shift-diagonal-subscheme. -/
theorem weightShiftDiagonal_le_ker (l : Dual K V) :
    weightShiftDiagonal l ≤ RingHom.ker (weightShiftEval 0 l 1) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨h, rfl⟩
  simp [weightShiftEval, SymmetricAlgebra.lift_ι_apply]

/-- Degenerate case: `Γ_0 = Δ × 𝔸¹` contains the diagonal, i.e. every point `(t, t, a)`.
Sanity for: rt-def-weight-shift-diagonal-subscheme. -/
theorem weightShiftDiagonal_zero_le_ker_diag (t : Dual K V) (a : K) :
    weightShiftDiagonal (0 : Dual K V) ≤ RingHom.ker (weightShiftEval t t a) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨h, rfl⟩
  simp [weightShiftEval, SymmetricAlgebra.lift_ι_apply]

/-- Non-instance: for `ť = ℚ`, `λ = id`, the point `(0, -λ, 1)` does not lie on `Γ_λ`.
Sanity for: rt-def-weight-shift-diagonal-subscheme. -/
theorem not_weightShiftDiagonal_le_ker_neg :
    ¬ weightShiftDiagonal (LinearMap.id : Dual ℚ ℚ) ≤
      RingHom.ker (weightShiftEval 0 (-LinearMap.id) 1) := by
  intro hle
  have := hle (Ideal.subset_span ⟨1, rfl⟩)
  rw [RingHom.mem_ker] at this
  norm_num [weightShiftEval, SymmetricAlgebra.lift_ι_apply] at this

end Module

section Sl2

open LieAlgebra LieAlgebra.SpecialLinear Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace AbstractCartan.Sanity

/-- `sl₂(ℂ)`: trace-zero `2 × 2` complex matrices. -/
abbrev sl2 : LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := sl (Fin 2) ℂ

/-- The basis vector `e = E₀₁` of `sl₂(ℂ)`. -/
def eSl2 : sl2 := single (0 : Fin 2) 1 (by decide) (1 : ℂ)

/-- The basis vector `f = E₁₀` of `sl₂(ℂ)`. -/
def fSl2 : sl2 := single (1 : Fin 2) 0 (by decide) (1 : ℂ)

/-- The basis vector `h = E₀₀ - E₁₁` of `sl₂(ℂ)`. -/
def hSl2 : sl2 := singleSubSingle (0 : Fin 2) 1 (1 : ℂ)

lemma val_one_one (x : sl2) :
    (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  have h : Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℂ) = 0 := LinearMap.mem_ker.mp x.prop
  rw [Matrix.trace_fin_two] at h
  linear_combination h

lemma decomp (x : sl2) :
    x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 • eSl2 + (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 • fSl2 +
      (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eSl2, fSl2, hSl2, val_one_one]

lemma lie_e_lie_e (x : sl2) :
    ⁅eSl2, ⁅eSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

lemma lie_f_lie_f (x : sl2) :
    ⁅fSl2, ⁅fSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

lemma lie_h_e : ⁅hSl2, eSl2⁆ = (2 : ℂ) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

lemma lie_e_h : ⁅eSl2, hSl2⁆ = (-2 : ℂ) • eSl2 := by
  rw [← lie_skew, lie_h_e, neg_smul]

lemma lie_f_h : ⁅fSl2, hSl2⁆ = (2 : ℂ) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

lemma lie_e_f : ⁅eSl2, fSl2⁆ = hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, fSl2, hSl2, Ring.lie_def]

lemma lie_f_e : ⁅fSl2, eSl2⁆ = -hSl2 := by
  rw [← lie_skew, lie_e_f]

lemma mem_of_smul_mem {I : LieIdeal ℂ sl2} {c : ℂ} (hc : c ≠ 0) {y : sl2} (h : c • y ∈ I) :
    y ∈ I := by
  have := SMulMemClass.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

lemma eq_top_of_h_mem {I : LieIdeal ℂ sl2} (hh : hSl2 ∈ I) : I = ⊤ := by
  have he : eSl2 ∈ I := by
    have := I.lie_mem (x := eSl2) hh
    rw [lie_e_h] at this
    exact mem_of_smul_mem (by norm_num) this
  have hf : fSl2 ∈ I := by
    have := I.lie_mem (x := fSl2) hh
    rw [lie_f_h] at this
    exact mem_of_smul_mem (by norm_num) this
  rw [eq_top_iff]
  intro x _
  rw [decomp x]
  exact add_mem (add_mem (SMulMemClass.smul_mem _ he) (SMulMemClass.smul_mem _ hf))
    (SMulMemClass.smul_mem _ hh)

lemma eq_top_of_ne_bot (I : LieIdeal ℂ sl2) (hI : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    refine not_forall_not.mp fun hcon => hI ((LieSubmodule.eq_bot_iff I).mpr fun m hm => ?_)
    by_contra h0
    exact hcon m ⟨hm, h0⟩
  by_cases hc : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · by_cases hb : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0
    · have hxh : x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 := by
        conv_lhs => rw [decomp x]
        rw [hb, hc]
        simp
      have ha : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := by
        intro ha
        apply hx0
        rw [hxh, ha, zero_smul]
      have : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 ∈ I := by rwa [← hxh]
      exact eq_top_of_h_mem (mem_of_smul_mem ha this)
    · have := I.lie_mem (x := fSl2) (I.lie_mem (x := fSl2) hxI)
      rw [lie_f_lie_f] at this
      have hf := mem_of_smul_mem (mul_ne_zero (by norm_num) hb) this
      have := I.lie_mem (x := eSl2) hf
      rw [lie_e_f] at this
      exact eq_top_of_h_mem this
  · have := I.lie_mem (x := eSl2) (I.lie_mem (x := eSl2) hxI)
    rw [lie_e_lie_e] at this
    have he := mem_of_smul_mem (mul_ne_zero (by norm_num) hc) this
    have := I.lie_mem (x := fSl2) he
    rw [lie_f_e] at this
    exact eq_top_of_h_mem (neg_mem_iff.mp this)

/-- `sl₂(ℂ)` is simple. -/
instance isSimple_sl2 : IsSimple ℂ sl2 where
  eq_bot_or_eq_top I := (eq_or_ne I ⊥).imp_right (eq_top_of_ne_bot I)
  non_abelian := by
    intro hab
    have h1 : ⁅hSl2, eSl2⁆ = 0 := hab.trivial _ _
    rw [lie_h_e] at h1
    have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h1
    simp [eSl2] at this

instance : Module.Finite ℂ sl2 :=
  Module.Finite.of_injective (LieSubalgebra.incl sl2).toLinearMap Subtype.val_injective

/-- `sl₂(ℂ)` has non-degenerate Killing form (Cartan's criterion). -/
instance : IsKilling ℂ sl2 := HasTrivialRadical.instIsKilling ℂ sl2

/-- The diagonal Cartan subalgebra of `sl₂(ℂ)`: the trace-zero diagonal matrices. -/
def cartanSl2 : LieSubalgebra ℂ sl2 where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
  add_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨by simp [hx1, hy1], by simp [hx2, hy2]⟩
  zero_mem' := by simp
  smul_mem' c x hx := by
    obtain ⟨hx1, hx2⟩ := hx
    exact ⟨by simp [hx1], by simp [hx2]⟩
  lie_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩ <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2,
      hy1, hy2]

lemma hSl2_mem : hSl2 ∈ cartanSl2 := by
  constructor <;> simp [hSl2]

/-- `h` as an element of `𝔥`. -/
def h₀ : cartanSl2 := ⟨hSl2, hSl2_mem⟩

/-- The coordinate `x ↦ x₀₀` on `𝔥`, so that `x = x₀₀ • h`. -/
def coord : cartanSl2 →ₗ[ℂ] ℂ where
  toFun x := ((x : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coord_h₀ : coord h₀ = 1 := by
  show (hSl2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
  simp [hSl2]

lemma eq_coord_smul (x : cartanSl2) : x = coord x • h₀ := by
  apply Subtype.ext
  have h := decomp (x : sl2)
  rw [x.2.1, x.2.2, zero_smul, zero_smul, zero_add, zero_add] at h
  exact h

lemma dual_eq (φ : Dual ℂ cartanSl2) : φ = φ h₀ • coord := by
  ext x
  conv_lhs => rw [eq_coord_smul x]
  simp [mul_comm]

instance : IsLieAbelian cartanSl2 := by
  refine ⟨fun x y => ?_⟩
  rw [eq_coord_smul x, eq_coord_smul y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- `𝔥` is a Cartan subalgebra: abelian and self-normalising (`⁅h, x⁆ ∈ 𝔥` forces `x ∈ 𝔥`). -/
instance : cartanSl2.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    have hx' := (LieSubalgebra.mem_normalizer_iff' cartanSl2 x).mp hx hSl2 hSl2_mem
    obtain ⟨h01, h10⟩ := hx'
    simp [hSl2, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply,
      Fin.sum_univ_two] at h01 h10
    refine ⟨?_, ?_⟩
    · linear_combination h01
    · linear_combination -h10 / 2

lemma lie_cartan_e (x : cartanSl2) :
    ⁅(x : sl2), eSl2⁆ = (2 * coord x) • eSl2 := by
  conv_lhs => rw [eq_coord_smul x]
  change ⁅coord x • hSl2, eSl2⁆ = _
  rw [smul_lie, lie_h_e, smul_smul, mul_comm]

/-- The root `α` of `(sl₂, 𝔥)`: the weight `x ↦ 2 x₀₀` of `e`. -/
def alphaWeight : LieModule.Weight ℂ cartanSl2 sl2 where
  toFun x := 2 * coord x
  genWeightSpace_ne_bot' := by
    rw [← LieSubmodule.nontrivial_iff_ne_bot]
    refine ⟨⟨⟨eSl2, ?_⟩, 0, fun h => ?_⟩⟩
    · rw [LieModule.mem_genWeightSpace]
      intro x
      refine ⟨1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
        LieSubalgebra.coe_bracket_of_module, lie_cartan_e]
      simp
    · have h' : eSl2 = 0 := congrArg Subtype.val h
      have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h'
      simp [eSl2] at this

lemma alphaWeight_apply (x : cartanSl2) : alphaWeight x = 2 * coord x := rfl

lemma alphaWeight_isNonZero : alphaWeight.IsNonZero := by
  intro h
  have := congrFun h h₀
  simp [alphaWeight_apply, coord_h₀] at this

/-- `α` as an element of `cartanSl2.root`. -/
def alpha : cartanSl2.root := ⟨alphaWeight, by simpa using alphaWeight_isNonZero⟩

/-- The root system of `(sl₂, 𝔥)`. -/
abbrev P := IsKilling.rootSystem cartanSl2

lemma root_alpha_apply (x : cartanSl2) : P.root alpha x = 2 * coord x := rfl

lemma root_alpha_h₀ : P.root alpha h₀ = 2 := by rw [root_alpha_apply, coord_h₀, mul_one]

/-- Every root is `±α`: `𝔥*` is a line and the root system is reduced. -/
lemma root_eq_or_eq_neg (i : cartanSl2.root) :
    P.root i = P.root alpha ∨ P.root i = -P.root alpha := by
  refine RootPairing.IsReduced.eq_or_eq_neg i alpha fun hli => ?_
  have hφ := dual_eq (P.root i)
  have hα := dual_eq (P.root alpha)
  rw [root_alpha_h₀] at hα
  have hrel : (2 : ℂ) • P.root i + -(P.root i h₀) • P.root alpha = 0 := by
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]
    conv_lhs => rw [hφ]
    conv_rhs => rw [hα]
    rw [smul_smul, smul_smul, mul_comm]
  exact two_ne_zero (LinearIndependent.pair_iff.mp hli _ _ hrel).1

lemma coroot_eq_or_eq_neg (i : cartanSl2.root) :
    (P.root i = P.root alpha ∧ P.coroot i = P.coroot alpha) ∨
      (P.root i = -P.root alpha ∧ P.coroot i = -P.coroot alpha) := by
  rcases root_eq_or_eq_neg i with h | h
  · exact Or.inl ⟨h, by rw [P.root.injective h]⟩
  · exact Or.inr ⟨h, P.coroot_eq_neg_iff.mpr (P.root_eq_neg_iff.mp h)⟩

/-- The base `{α}` of the root system of `(sl₂, 𝔥)`. -/
def baseSl2 : P.Base where
  support := {alpha}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (P.ne_zero alpha)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (P.ne_zero' alpha)
  root_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    rcases root_eq_or_eq_neg i with h | h
    · exact Or.inl (h ▸ AddSubmonoid.subset_closure rfl)
    · exact Or.inr (by rw [h, neg_neg]; exact AddSubmonoid.subset_closure rfl)
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    rcases coroot_eq_or_eq_neg i with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl (h ▸ AddSubmonoid.subset_closure rfl)
    · exact Or.inr (by rw [h, neg_neg]; exact AddSubmonoid.subset_closure rfl)

/-- `sl₂(ℂ)` with its diagonal Cartan subalgebra and the base `{α}`. -/
def sl2CartanBase : CartanBase ℂ sl2 where
  cartan := cartanSl2
  base := baseSl2

lemma coroot_alpha : P.coroot alpha = h₀ := by
  have h2 : P.root alpha (P.coroot alpha) = 2 := P.root_coroot_two alpha
  rw [eq_coord_smul (P.coroot alpha), map_smul, root_alpha_h₀, smul_eq_mul] at h2
  rw [eq_coord_smul (P.coroot alpha), show coord (P.coroot alpha) = 1 by linear_combination h2 / 2,
    one_smul]

/-- `𝔥* ≃ 𝔥`, `φ ↦ (φ(h)/2)·h`: it sends `±α` to `±h = ±α^∨`. -/
def dualToCartan : Dual ℂ cartanSl2 ≃ₗ[ℂ] cartanSl2 :=
  LinearEquiv.ofLinearMap ((2 : ℂ)⁻¹ • (Dual.eval ℂ cartanSl2 h₀).smulRight h₀)
    (coord.smulRight ((2 : ℂ) • coord))
    (by
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply, Dual.eval_apply, smul_eq_mul, coord_h₀, LinearMap.id_coe,
        id_eq, smul_smul]
      conv_rhs => rw [eq_coord_smul x]
      congr 1
      ring)
    (by
      refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply, Dual.eval_apply, smul_eq_mul, map_smul, coord_h₀,
        LinearMap.id_coe, id_eq]
      conv_rhs => rw [dual_eq φ]
      simp only [LinearMap.smul_apply, smul_eq_mul]
      ring)

lemma dualToCartan_apply (φ : Dual ℂ cartanSl2) : dualToCartan φ = ((2 : ℂ)⁻¹ * φ h₀) • h₀ := by
  simp [dualToCartan, smul_smul]

/-- The root system of `(sl₂, 𝔥)` is isomorphic to its flip: `A₁` is Langlands self-dual. -/
def selfDualEquiv : RootPairing.Equiv P P.flip :=
  RootPairing.Equiv.mk' P P.flip dualToCartan (Equiv.refl _) fun i => by
    rw [Equiv.refl_apply, RootPairing.flip_root, dualToCartan_apply]
    rcases coroot_eq_or_eq_neg i with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · rw [hr, hc, root_alpha_h₀, coroot_alpha]
      norm_num
    · rw [hr, hc, LinearMap.neg_apply, root_alpha_h₀, coroot_alpha]
      norm_num

/-- Inhabitant: the Langlands-dual datum of `sl₂(ℂ)` (Lie algebra of `SL₂`): `sl₂(ℂ)` (Lie algebra
of `PGL₂`) with the same Cartan `𝔥` and base `{α}`, whose root system is the flip of that of
`sl₂` (`A₁` is Langlands self-dual).
Sanity for: rt-def-langlands-dual-lie-theoretic-data. -/
def sl2LanglandsDual : LanglandsDualData ℂ sl2CartanBase sl2 where
  cartan := cartanSl2
  base := baseSl2
  isLanglandsDual := ⟨selfDualEquiv⟩

/-- The derived algebra `[𝔤, 𝔤]` lies in every submodule containing all brackets. -/
lemma derivedSeries_one_le {M : Type*} [LieRing M] [LieAlgebra ℂ M] (P : Submodule ℂ M)
    (hP : ∀ a b : M, ⁅a, b⁆ ∈ P) : (derivedSeries ℂ M 1).toSubmodule ≤ P := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro _ ⟨a, -, b, -, rfl⟩
  exact hP a b

/-- A Lie algebra in which every bracket of brackets vanishes is solvable. -/
lemma isSolvable_of_lie_lie {M : Type*} [LieRing M] [LieAlgebra ℂ M]
    (h : ∀ a b c d : M, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 0) : IsSolvable M := by
  have h1 : ∀ a b : M, ∀ y ∈ derivedSeries ℂ M 1, ⁅y, ⁅a, b⁆⁆ = 0 := fun a b y hy => by
    have := derivedSeries_one_le (LinearMap.ker (ad ℂ M ⁅a, b⁆)) (fun c d => h a b c d) hy
    rw [LinearMap.mem_ker, ad_apply] at this
    rw [← lie_skew, this, neg_zero]
  refine IsSolvable.mk (R := ℂ) (k := 2) ?_
  have h2 : derivedSeries ℂ M 2 = ⁅derivedSeries ℂ M 1, derivedSeries ℂ M 1⁆ := by
    simp only [derivedSeriesOfIdeal_succ]
  rw [h2, LieSubmodule.lie_eq_bot_iff]
  intro x hx y hy
  have := derivedSeries_one_le (LinearMap.ker (ad ℂ M x)) (fun a b => h1 a b x hx) hy
  rwa [LinearMap.mem_ker, ad_apply] at this

lemma eSl2_ne_zero : eSl2 ≠ 0 := by
  intro h
  have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
  simp [eSl2] at this

/-- `sl₂(ℂ)` is not solvable (it is simple). -/
lemma not_isSolvable_top : ¬ IsSolvable (⊤ : LieSubalgebra ℂ sl2) := by
  intro hs
  have : IsSolvable sl2 :=
    (LieSubalgebra.topEquiv (R := ℂ) (L := sl2)).symm.injective.lieAlgebra_isSolvable
  have h := radical_eq_top_of_isSolvable ℂ sl2
  rw [HasTrivialRadical.radical_eq_bot] at h
  have he : eSl2 ∈ (⊥ : LieIdeal ℂ sl2) := h ▸ LieSubmodule.mem_top eSl2
  exact eSl2_ne_zero ((LieSubmodule.mem_bot eSl2).mp he)

/-- A subalgebra cut out by one linear equation `ℓ = 0` is Borel once it is solvable: any larger
subalgebra contains some `y` with `ℓ y ≠ 0`, hence all of `sl₂(ℂ)`, which is not solvable. -/
lemma isBorel_of_ker {b : LieSubalgebra ℂ sl2} (ℓ : sl2 →ₗ[ℂ] ℂ) (hb : ∀ x, x ∈ b ↔ ℓ x = 0)
    (hs : IsSolvable b) : b.IsBorel := by
  refine ⟨hs, fun c hc hle => ?_⟩
  by_contra hnle
  obtain ⟨y, hyc, hyb⟩ := Set.not_subset.mp hnle
  have hy : ℓ y ≠ 0 := fun h => hyb ((hb y).mpr h)
  have htop : c = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z - (ℓ z / ℓ y) • y ∈ b := (hb _).mpr (by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy, sub_self])
    have := c.add_mem (hle hz) (c.smul_mem (ℓ z / ℓ y) hyc)
    rwa [sub_add_cancel] at this
  exact not_isSolvable_top (htop ▸ hc)

/-- The equation `x₁₀ = 0` of the upper Borel subalgebra. -/
def ellU : sl2 →ₗ[ℂ] ℂ where
  toFun x := (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The equation `x₀₀ + x₀₁ - x₁₀ - x₁₁ = 0` of the stabiliser of the line `ℂ·(1, 1)`. -/
def ellV : sl2 →ₗ[ℂ] ℂ where
  toFun x := (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 -
    (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 - (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  map_add' x y := by
    simp only [show ((x + y : sl2) : Matrix (Fin 2) (Fin 2) ℂ) = x + y from rfl, Matrix.add_apply]
    ring
  map_smul' c x := by
    simp only [show ((c • x : sl2) : Matrix (Fin 2) (Fin 2) ℂ) = c • x from rfl,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The upper Borel subalgebra `b = span(h, e)` (stabiliser of the line `ℂ·(1, 0)`). -/
def bU : LieSubalgebra ℂ sl2 where
  carrier := {x | ellU x = 0}
  add_mem' {x y} hx hy := by
    change _ = _ at hx hy ⊢
    rw [map_add, hx, hy, add_zero]
  zero_mem' := map_zero ellU
  smul_mem' c x hx := by
    change _ = _ at hx ⊢
    rw [map_smul, hx, smul_zero]
  lie_mem' {x y} hx hy := by
    change (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 at hx
    change (y : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 at hy
    change ((⁅x, y⁆ : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]

/-- The Borel subalgebra `b' = exp(ad f)(b) = span(h + 2f, e - h - f)`, the stabiliser of
`ℂ·(1, 1)`. -/
def bV : LieSubalgebra ℂ sl2 where
  carrier := {x | ellV x = 0}
  add_mem' {x y} hx hy := by
    change _ = _ at hx hy ⊢
    rw [map_add, hx, hy, add_zero]
  zero_mem' := map_zero ellV
  smul_mem' c x hx := by
    change _ = _ at hx ⊢
    rw [map_smul, hx, smul_zero]
  lie_mem' {x y} hx hy := by
    change ellV x = 0 at hx
    change ellV y = 0 at hy
    change ellV ⁅x, y⁆ = 0
    simp only [ellV, LinearMap.coe_mk, AddHom.coe_mk] at hx hy ⊢
    have hx' : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
        (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
      rw [val_one_one] at hx; linear_combination -hx
    have hy' : (y : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 2 * (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
        (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
      rw [val_one_one] at hy; linear_combination -hy
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, val_one_one x, val_one_one y, hx', hy']
    ring

lemma val_one_zero_of_mem_bU (x : bU) : ((x : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := x.2

lemma val_one_zero_of_mem_bV (x : bV) : ((x : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
    2 * ((x : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      ((x : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
  have hx : ellV x = 0 := x.2
  simp only [ellV, LinearMap.coe_mk, AddHom.coe_mk, val_one_one] at hx
  linear_combination -hx

lemma isBorel_bU : bU.IsBorel :=
  isBorel_of_ker ellU (fun _ => Iff.rfl) (isSolvable_of_lie_lie fun a b c d => by
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two,
      val_one_zero_of_mem_bU, val_one_one] <;> ring)

lemma isBorel_bV : bV.IsBorel :=
  isBorel_of_ker ellV (fun _ => Iff.rfl) (isSolvable_of_lie_lie fun a b c d => by
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two,
      val_one_zero_of_mem_bV, val_one_one] <;> ring)

lemma finrank_sl2 : finrank ℂ sl2 = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
  have hr : LinearMap.range (Matrix.traceLinearMap (Fin 2) ℂ ℂ) = ⊤ :=
    LinearMap.range_eq_top.mpr fun c => ⟨Matrix.single 0 0 c, by simp⟩
  rw [hr, finrank_top, Module.finrank_matrix] at h
  simp only [Fintype.card_fin, Module.finrank_self] at h
  change finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)) = 3
  omega

lemma lie_fSl2_val_zero_zero (y : sl2) :
    ((⁅fSl2, y⁆ : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = -(y : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
  simp [fSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]

lemma lie_fSl2_val_zero_one (y : sl2) :
    ((⁅fSl2, y⁆ : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
  simp [fSl2, Ring.lie_def, Matrix.mul_apply]

lemma lie_fSl2_val_one_zero (y : sl2) :
    ((⁅fSl2, y⁆ : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - (y : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
  simp [fSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]

lemma lie_fSl2_val_one_one (y : sl2) :
    ((⁅fSl2, y⁆ : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
  simp [fSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]

lemma ad_fSl2_pow_three : ad ℂ sl2 fSl2 ^ 3 = 0 := by
  refine LinearMap.ext fun y => Subtype.ext ?_
  simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, ad_apply, LinearMap.zero_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-LieSubalgebra.coe_bracket, lie_fSl2_val_zero_zero, lie_fSl2_val_zero_one,
      lie_fSl2_val_one_zero, lie_fSl2_val_one_one]

lemma isNilpotent_ad_fSl2 : IsNilpotent (ad ℂ sl2 fSl2) := ⟨3, ad_fSl2_pow_three⟩

/-- `exp(ad f) y = (1 + f) y (1 - f)`, entrywise. -/
lemma val_expAd_fSl2 (y : sl2) : ((expAd ℂ sl2 fSl2 y : sl2) : Matrix (Fin 2) (Fin 2) ℂ) =
    !![(y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1,
      (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1;
      (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (y : Matrix (Fin 2) (Fin 2) ℂ) 1 0 -
        (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1 - (y : Matrix (Fin 2) (Fin 2) ℂ) 1 1,
      (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (y : Matrix (Fin 2) (Fin 2) ℂ) 1 1] := by
  unfold expAd
  rw [finrank_sl2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
    LinearMap.smul_apply, pow_succ, pow_zero, one_mul,
    Module.End.mul_apply, Module.End.one_apply, ad_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-LieSubalgebra.coe_bracket, lie_fSl2_val_zero_zero, lie_fSl2_val_zero_one,
      lie_fSl2_val_one_zero, lie_fSl2_val_one_one, Nat.factorial,
      show ∀ (u v : sl2), ((u + v : sl2) : Matrix (Fin 2) (Fin 2) ℂ) = u + v from fun _ _ => rfl,
      show ∀ (c : ℂ) (u : sl2), ((c • u : sl2) : Matrix (Fin 2) (Fin 2) ℂ) = c • u from
        fun _ _ => rfl] <;> ring

/-- `exp(ad f)`, restricted to a Lie algebra map `b → b'`. -/
def expAdFSl2 : bU →ₗ⁅ℂ⁆ bV where
  toFun y := ⟨expAd ℂ sl2 fSl2 y, by
    change ellV _ = 0
    simp only [ellV, LinearMap.coe_mk, AddHom.coe_mk, val_expAd_fSl2]
    simp [val_one_zero_of_mem_bU]
    ring⟩
  map_add' y z := Subtype.ext (map_add _ _ _)
  map_smul' c y := Subtype.ext (map_smul _ _ _)
  map_lie' {y z} := by
    refine Subtype.ext (Subtype.ext ?_)
    change ((expAd ℂ sl2 fSl2 ⁅(y : sl2), (z : sl2)⁆ : sl2) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((⁅expAd ℂ sl2 fSl2 y, expAd ℂ sl2 fSl2 z⁆ : sl2) : Matrix (Fin 2) (Fin 2) ℂ)
    rw [val_expAd_fSl2]
    simp only [show ∀ a b : sl2, ((⁅a, b⁆ : sl2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (a : Matrix (Fin 2) (Fin 2) ℂ) * b - b * a from fun _ _ => rfl, val_expAd_fSl2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma hSl2_mem_bU : hSl2 ∈ bU := by
  change (hSl2 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  simp [hSl2]

lemma hSl2_not_mem_bV : hSl2 ∉ bV := by
  intro h
  change ellV hSl2 = 0 at h
  simp [ellV, hSl2] at h

/-- The linear form `x ↦ x₀₀ + x₀₁` (first coordinate of `x·(1, 1)`). -/
def ellW : sl2 →ₗ[ℂ] ℂ where
  toFun x := (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  map_add' x y := by
    simp only [show ((x + y : sl2) : Matrix (Fin 2) (Fin 2) ℂ) = x + y from rfl, Matrix.add_apply]
    ring
  map_smul' c x := by
    simp only [show ((c • x : sl2) : Matrix (Fin 2) (Fin 2) ℂ) = c • x from rfl,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Elements of `[b', b']` kill `(1, 1)`; in particular `x₀₀ + x₀₁ = 0`. -/
lemma ellW_eq_zero_of_mem_derived {z : bV} (hz : z ∈ derivedSeries ℂ bV 1) :
    ellW (z : sl2) = 0 := by
  have := derivedSeries_one_le (LinearMap.ker (ellW.comp (bV.incl : bV →ₗ[ℂ] sl2)))
    (fun a b => by
      rw [LinearMap.mem_ker]
      change ellW ((⁅a, b⁆ : bV) : sl2) = 0
      simp [ellW, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two,
        val_one_zero_of_mem_bV, val_one_one]
      ring) hz
  exact this

/-- Non-instance: over `sl₂(ℂ)` the abstract Cartan algebra is not the space of all
families `s_b ∈ b/[b,b]`. With `b = span(h, e)`, `b' = exp(ad f)(b) = span(h + 2f, e - h - f)`,
the family `s_b = [h]`, `s_b' = 0` (zero elsewhere) is not compatible with `exp(ad f)`, since
`[h + 2f] ≠ 0` in `b'/[b',b'] = b'/ℂ(e - h - f)`.
Sanity for: rt-def-abstract-cartan-algebra. -/
theorem abstractCartan_sl2_ne_top : abstractCartan ℂ sl2 ≠ ⊤ := by
  classical
  intro htop
  let B : borelSubalgebras ℂ sl2 := ⟨bU, isBorel_bU⟩
  let B' : borelSubalgebras ℂ sl2 := ⟨bV, isBorel_bV⟩
  have hne : B' ≠ B := by
    intro h
    have h' : bV = bU := congrArg Subtype.val h
    exact hSl2_not_mem_bV (h' ▸ hSl2_mem_bU)
  let s : ∀ b : borelSubalgebras ℂ sl2, b.1.CartanFibre :=
    Pi.single B (LieSubmodule.Quotient.mk' _ ⟨hSl2, hSl2_mem_bU⟩)
  have hs : s ∈ abstractCartan ℂ sl2 := htop ▸ Submodule.mem_top
  have key := hs fSl2 isNilpotent_ad_fSl2 B B' expAdFSl2 fun _ => rfl
  simp only [s, Pi.single_eq_same, Pi.single_eq_of_ne hne,
    LieSubalgebra.cartanFibreMap_mk] at key
  have hmem := ellW_eq_zero_of_mem_derived (LieSubmodule.Quotient.mk_eq_zero'.mp key)
  change ellW (expAd ℂ sl2 fSl2 hSl2) = 0 at hmem
  simp [ellW, val_expAd_fSl2, hSl2] at hmem

/-- The lower nilpotent subalgebra `ℂ·f` (trace-zero matrices with `x₀₀ = x₀₁ = 0`). -/
def nMinus : LieSubalgebra ℂ sl2 where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 ∧ (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0}
  add_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨by simp [hx1, hy1], by simp [hx2, hy2]⟩
  zero_mem' := by simp
  smul_mem' c x hx := by
    obtain ⟨hx1, hx2⟩ := hx
    exact ⟨by simp [hx1], by simp [hx2]⟩
  lie_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩ <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2,
      hy1, hy2]

/-- The only positive root of `(sl₂, 𝔥)` for the base `{α}` is `α`. -/
lemma root_eq_of_isPos (i : cartanSl2.root) (hi : baseSl2.IsPos i) : P.root i = P.root alpha := by
  rcases root_eq_or_eq_neg i with h | h
  · exact h
  exfalso
  have hh := RootPairing.Base.height_eq_sum (b := baseSl2) (i := i) (f := fun _ => -1)
    (by rw [h]; simp [baseSl2])
  rw [RootPairing.Base.isPos_iff, hh] at hi
  simp [baseSl2] at hi

lemma eSl2_mem_rootSpace : eSl2 ∈ rootSpace cartanSl2 (alpha.1 : cartanSl2 → ℂ) := by
  rw [rootSpace, LieModule.mem_genWeightSpace]
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
    LieSubalgebra.coe_bracket_of_module, lie_cartan_e]
  simp [alpha, alphaWeight_apply]

/-- Non-instance: for `sl₂(ℂ)` the nilradicals `ň⁺ ∋ e` and `ň⁻ ⊆ ℂ·f` differ.
Sanity for: rt-def-langlands-dual-lie-theoretic-data. -/
theorem sl2LanglandsDual_nilradical_one_ne :
    sl2LanglandsDual.nilradical 1 ≠ sl2LanglandsDual.nilradical (-1) := by
  intro h
  have he : eSl2 ∈ sl2LanglandsDual.nilradical 1 := by
    apply LieSubalgebra.subset_lieSpan
    refine Set.mem_iUnion₂.mpr
      ⟨alpha, baseSl2.isPos_of_mem_support (Finset.mem_singleton_self _), ?_⟩
    simp only [Units.val_one, one_smul]
    exact eSl2_mem_rootSpace
  have hle : sl2LanglandsDual.nilradical (-1) ≤ nMinus := by
    refine LieSubalgebra.lieSpan_le.mpr (Set.iUnion₂_subset fun α hα z hz => ?_)
    have hα2 : (α.1 : cartanSl2 → ℂ) h₀ = 2 := by
      rw [← root_alpha_h₀, ← root_eq_of_isPos α hα]
      rfl
    have hl := IsKilling.lie_eq_smul_of_mem_rootSpace hz h₀
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at hl
    change ⁅hSl2, z⁆ = -((α.1 : cartanSl2 → ℂ) h₀) • z at hl
    rw [hα2] at hl
    have h00 := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hl
    have h01 := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hl
    simp [hSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    exact ⟨h00, by linear_combination h01 / 4⟩
  have := (hle (h ▸ he)).2
  simp [eSl2] at this

end AbstractCartan.Sanity

end Sl2

