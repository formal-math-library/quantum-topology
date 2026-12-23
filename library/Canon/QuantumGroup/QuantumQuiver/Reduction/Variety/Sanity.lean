/-
Tests for the graded algebra of semi-invariants and the multiplicative quiver variety.
-/
import Canon.Lemmas.ShortProofs.QuiverReductionTests.LocusArrow
import Canon.Lemmas.ShortProofs.QuiverReductionTests.LocusLines
import Canon.Lemmas.ShortProofs.QuiverReductionTests.LocusPoints
import Canon.Lemmas.ShortProofs.QuiverReductionTests.VarietyExamples
import Canon.Lemmas.ShortProofs.QuiverSheaf.ProjInverts
import Canon.QuantumGroup.QuantumQuiver.HamiltonianLocus.Sanity
import Canon.QuantumGroup.QuantumQuiver.Reduction.Sanity
import Canon.QuantumGroup.QuantumQuiver.Reduction.Variety
import Canon.QuantumGroup.QuantumQuiver.Reduction.Variety.Sanity.Witnesses.Coefficients

/-!
# Tests for the multiplicative quiver variety

The ideal of a fibre is stable under the action, so a class is of degree `m` exactly when it is a
semi-invariant of weight `θ ^ m`.  The variety is empty unless `∏ g_v ^ d_v = 1` and `θ · d = 0`.
It is proper over the affine quotient, and for `θ = 0` it is the affine quotient.  A representation
of the fibre has a point in it, and one only, exactly when some semi-invariant of positive degree
does not vanish at the representation; these are the closed points.

Values over one and for `θ = (1, -1)`, or `θ = 0` for a loop: a loop on a line gives `M_fr(Q, d)°`
itself, an arrow between lines one point, and `n` such arrows a variety in which the representations
of the arrows alone form a projective space.  For an arrow between planes the determinant is of
degree one.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Polynomial

namespace QuantumGroup.VarietySanity

open SourceTargetQuiver ReductiveDatum ShortProofs.QuiverReductionTests

section Graded

variable {Z : Type*} [CommRing Z] [Algebra ℂ Z] {Q : SourceTargetQuiver} {d : Q.I₀ → ℕ}
  (σ : GlModuleAlgebra d Z) (I : Ideal Z) (θ : Q.I₀ → ℤ)

/-- A monomial of degree `m` is of degree `n` only if `m = n` or it is zero. -/
theorem monomial_grading_iff (m n : ℕ) (f : σ.semiInvariants I θ m) :
    σ.homogeneous I θ m f ∈ σ.semiInvariantGrading I θ n ↔ m = n ∨ f.1 ∈ I := by
  constructor
  · intro h
    by_cases hmn : m = n
    · exact Or.inl hmn
    · refine Or.inr (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
      have h' := h m hmn
      rwa [GlModuleAlgebra.homogeneous, Polynomial.coeff_monomial, if_pos rfl] at h'
  · rintro (rfl | h)
    · exact σ.homogeneous_mem I θ m f
    · intro k _
      simp [GlModuleAlgebra.homogeneous, Ideal.Quotient.eq_zero_iff_mem.2 h]

/-- The homogeneous element of a semi-invariant has its class as coefficient. -/
theorem homogeneous_coeff (m : ℕ) (f : σ.semiInvariants I θ m) :
    (σ.homogeneous I θ m f).1.coeff m = Ideal.Quotient.mk I f.1 := by
  simp [GlModuleAlgebra.homogeneous]

/-- If the ideal is stable under the action, the part of degree `m` consists of the classes that
are semi-invariants of weight `θ ^ m`, whatever the lift. -/
theorem monomial_mem_iff (hI : ∀ v (X' : (gl (d v)).lieAlgebra ℂ), ∀ z ∈ I,
      (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ X') z ∈ I) (m : ℕ) (z : Z) :
    Polynomial.monomial m (Ideal.Quotient.mk I z) ∈ σ.semiInvariantAlgebra I θ ↔
      z ∈ σ.semiInvariants I θ m := by
  refine ⟨fun h => ?_, fun h => (σ.homogeneous I θ m ⟨z, h⟩).2⟩
  have h' := h m
  rw [Polynomial.coeff_monomial, if_pos rfl] at h'
  obtain ⟨w, hw, e⟩ := h'
  have hzw : z - w ∈ I := Ideal.Quotient.eq.1 e.symm
  have key : ∀ v (X' : (gl (d v)).lieAlgebra ℂ) (c : ℂ),
      (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ X') w - c • w ∈ I →
        (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ X') z - c • z ∈ I := fun v X' c h => by
    have h1 := I.add_mem h (I.sub_mem (hI v X' _ hzw) (Submodule.smul_of_tower_mem I c hzw))
    convert h1 using 1
    rw [map_sub, smul_sub]
    abel
  have key0 : ∀ v (X' : (gl (d v)).lieAlgebra ℂ),
      (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ X') w ∈ I →
        (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ X') z ∈ I := fun v X' h => by
    simpa using key v X' 0 (by simpa using h)
  exact fun v => ⟨fun μ => key v _ _ ((hw v).1 μ),
    fun p => ⟨key0 v _ ((hw v).2 p).1, key0 v _ ((hw v).2 p).2⟩⟩

end Graded

section General

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} (g : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ)

/-- The ideal of a fibre is stable under the action, so on the fibres of the source the algebra
consists of all semi-invariants of the ring of the fibre. -/
theorem fibre_monomial_mem_iff (m : ℕ) (z : FramedLocusRing ℂ Q d) :
    Polynomial.monomial m (Ideal.Quotient.mk (FramedLocusRing.fibreIdeal ℂ Q d g) z) ∈
        (FramedLocusRing.action Q d).semiInvariantAlgebra
          (FramedLocusRing.fibreIdeal ℂ Q d g) θ ↔
      z ∈ (FramedLocusRing.action Q d).semiInvariants (FramedLocusRing.fibreIdeal ℂ Q d g) θ m :=
  monomial_mem_iff _ _ _ (fun v X' _ hz => act_mem_locusIdeal g v X' hz) m z

/-- For `θ = 0` the variety is the affine quotient: its functions are the invariant classes. -/
theorem variety_zero_affine_quotient :
    IsAffineOpen (⊤ : (multiplicativeQuiverVariety Q d g (0 : Q.I₀ → ℤ)).Opens) ∧
      ∃ τ : Γ(multiplicativeQuiverVariety Q d g (0 : Q.I₀ → ℤ), ⊤) →+*
          FramedLocusRing ℂ Q d ⧸ FramedLocusRing.fibreIdeal ℂ Q d g,
        Function.Injective τ ∧
          Set.range τ = Ideal.Quotient.mk (FramedLocusRing.fibreIdeal ℂ Q d g) ''
            (FramedLocusRing.action Q d).semiInvariants (FramedLocusRing.fibreIdeal ℂ Q d g) 0 0 :=
  variety_zero_eq_affineQuotient _ _

variable {g θ} [Fintype Q.I₀]

/-- The variety is empty unless `∏ g_v ^ d_v = 1` and `θ · d = 0`. -/
theorem variety_nonempty (h : Nonempty (multiplicativeQuiverVariety Q d g θ)) :
    ∏ v, g v ^ d v = 1 ∧ ∑ v, θ v * (d v : ℤ) = 0 := by
  refine ⟨?_, sum_mul_eq_zero h⟩
  by_contra hg
  exact ne_top_of_nonempty h (HamiltonianLocusSanity.fibre_empty g
    (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hg)))

end General

section Points

open ShortProofs.QuiverReduction ShortProofs.QuiverSheaf

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {g : Q.I₀ → ℂ} {θ : Q.I₀ → ℤ}

/-- `P` is the point of the representation `x`: the same semi-invariants vanish at both. -/
def IsPointOf (P : multiplicativeQuiverVariety Q d g θ) (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) :
    Prop :=
  ∀ (m : ℕ) (f : (FramedLocusRing.action Q d).semiInvariants (FramedLocusRing.fibreIdeal ℂ Q d g)
    θ m), P ∈ Proj.basicOpen _ ((FramedLocusRing.action Q d).homogeneous
      (FramedLocusRing.fibreIdeal ℂ Q d g) θ m f) ↔ x f ≠ 0

theorem isPointOf_pointOf {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : ∀ z ∈ FramedLocusRing.fibreIdeal ℂ Q d g, x z = 0) {m : ℕ} (hm : 0 < m)
    (f : (FramedLocusRing.action Q d).semiInvariants (FramedLocusRing.fibreIdeal ℂ Q d g) θ m)
    (hf : x f ≠ 0) : IsPointOf (pointOf x hx hm f hf) x :=
  fun _ h => pointOf_mem_basicLocus_iff x hx hm f hf h

/-- A point that lies in every `D(f)` with `P'` specializes to `P'`. -/
theorem specializes_of_basicOpen {P P' : multiplicativeQuiverVariety Q d g θ}
    (h : ∀ m (f : FibreSemi d g θ m), P' ∈ Proj.basicOpen _ (fibreClass f) →
      P ∈ Proj.basicOpen _ (fibreClass f)) : P ⤳ P' := by
  refine specializes_iff_forall_open.2 fun U hU hP' => ?_
  obtain ⟨n, t, -, ht, hP, hle⟩ := exists_basicOpen_le
    (U := (⟨U, hU⟩ : (multiplicativeQuiverVariety Q d g θ).Opens)) hP'
  obtain ⟨f, rfl⟩ := exists_eq_homogeneous ht
  exact hle (h n f hP)

/-- A representation has at most one point. -/
theorem IsPointOf.unique {P P' : multiplicativeQuiverVariety Q d g θ}
    {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ} (h : IsPointOf P x) (h' : IsPointOf P' x) : P = P' :=
  ((specializes_of_basicOpen fun m f hf => (h m f).2 ((h' m f).1 hf)).antisymm
    (specializes_of_basicOpen fun m f hf => (h' m f).2 ((h m f).1 hf))).eq

/-- **The points**: a representation of the fibre has one in the variety, and only one, exactly when
some semi-invariant of positive degree does not vanish at it. -/
theorem existsUnique_isPointOf_iff {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : ∀ z ∈ FramedLocusRing.fibreIdeal ℂ Q d g, x z = 0) :
    (∃! P : multiplicativeQuiverVariety Q d g θ, IsPointOf P x) ↔ ∃ m, 0 < m ∧
      ∃ f ∈ (FramedLocusRing.action Q d).semiInvariants (FramedLocusRing.fibreIdeal ℂ Q d g) θ m,
        x f ≠ 0 := by
  refine ⟨fun ⟨P, hP, _⟩ => ?_, fun ⟨m, hm, f, hf, hxf⟩ =>
    ⟨_, isPointOf_pointOf hx hm ⟨f, hf⟩ hxf, fun _ h => h.unique (isPointOf_pointOf hx hm _ hxf)⟩⟩
  obtain ⟨n, t, hn, ht, hPt, -⟩ := exists_basicOpen_le (U := ⊤) (x := P) trivial
  obtain ⟨f, rfl⟩ := exists_eq_homogeneous ht
  exact ⟨n, hn, f, f.2, (hP n f).1 hPt⟩

/-- For `θ = 0` every representation of the fibre has a point. -/
theorem existsUnique_isPointOf_zero {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : ∀ z ∈ FramedLocusRing.fibreIdeal ℂ Q d g, x z = 0) :
    ∃! P : multiplicativeQuiverVariety Q d g (0 : Q.I₀ → ℤ), IsPointOf P x :=
  (existsUnique_isPointOf_iff hx).2 ⟨1, one_pos, 1, (oneClass _ _).2, by simp⟩

/-- **The closed points are those of the representations of the fibre.** -/
theorem isClosed_singleton_iff {P : multiplicativeQuiverVariety Q d g θ} :
    IsClosed {P} ↔ ∃ x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ,
      (∀ z ∈ FramedLocusRing.fibreIdeal ℂ Q d g, x z = 0) ∧ IsPointOf P x := by
  let I := FramedLocusRing.fibreIdeal ℂ Q d g
  obtain ⟨n, t, hn, ht, hPt, -⟩ := exists_basicOpen_le (U := ⊤) (x := P) trivial
  obtain ⟨f, rfl⟩ := exists_eq_homogeneous ht
  constructor
  · intro hP
    let U : Set ((FramedLocusRing ℂ Q d ⧸ I)[X]) := {p | ∃ m, ∃ r : FibreSemi d g θ m,
      P ∉ Proj.basicOpen _ (fibreClass r) ∧ (fibreClass r).1 = p}
    have hf : (fibreClass f).1 ∉ (Ideal.span U).radical := by
      rintro ⟨N, hN⟩
      obtain ⟨k, c, u, hu⟩ := Submodule.mem_span_set'.1 hN
      choose K r hPr hr using fun i => (u i).2
      obtain ⟨f', hf'⟩ := exists_fibreClass_eq_pow f N
      obtain ⟨s, -, hs⟩ := exists_homogeneous_coefficients r f' (by
        rw [hf', SubmonoidClass.coe_pow, ← hu, funext hr]
        exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      refine hPt ((P : ProjectiveSpectrum _).isPrime.mem_of_pow_mem N ?_)
      rw [← hf', ← hs]
      exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (not_not.1 (hPr i))
    obtain ⟨y, hy, hyf⟩ : ∃ y : (FramedLocusRing ℂ Q d ⧸ I)[X] →ₐ[ℂ] ℂ,
        (∀ p ∈ Ideal.span U, y p = 0) ∧ y (fibreClass f).1 ≠ 0 := by
      by_contra! h
      exact hf (mem_radical_of_forall_eval_eq_zero _ h)
    let x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ :=
      (y.comp Polynomial.CAlgHom).comp (Ideal.Quotient.mkₐ ℂ I)
    have hyx : ∀ {m} (r : FibreSemi d g θ m), y (fibreClass r).1 = x r * y Polynomial.X ^ m :=
      fun {m} r => by
        change y (Polynomial.monomial m (Ideal.Quotient.mk I r.1)) = _
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
    have hx : ∀ z ∈ I, x z = 0 := fun z hz => by
      change y (Polynomial.C (Ideal.Quotient.mk I z)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hz, map_zero, map_zero]
    have hxf : x f ≠ 0 := left_ne_zero_of_mul (hyx f ▸ hyf)
    have hX : y Polynomial.X ≠ 0 := fun h => hyf (by rw [hyx, h, zero_pow hn.ne', mul_zero])
    have hP' := isPointOf_pointOf hx hn f hxf
    suffices P ⤳ pointOf x hx hn f hxf from
      ⟨x, hx, hP.closure_subset this.mem_closure ▸ hP'⟩
    refine specializes_of_basicOpen fun m r hr => not_not.1 fun h => (hP' m r).1 hr ?_
    have h0 := hy _ (Ideal.subset_span ⟨_, r, h, rfl⟩)
    rw [hyx] at h0
    exact (mul_eq_zero.1 h0).resolve_right (pow_ne_zero _ hX)
  · rintro ⟨x, hx, hPx⟩
    refine isClosed_of_closure_subset fun P' hP' => IsPointOf.unique (x := x) ?_ hPx
    have hsp : ∀ {m} (r : FibreSemi d g θ m), P' ∈ Proj.basicOpen _ (fibreClass r) → x r ≠ 0 :=
      fun {m} r hr => by
        obtain ⟨_, h, rfl⟩ := mem_closure_iff.1 hP' _ (Proj.basicOpen _ (fibreClass r)).isOpen hr
        exact (hPx m r).1 h
    obtain ⟨k, t, hk, ht, hPt, -⟩ := exists_basicOpen_le (U := ⊤) (x := P') trivial
    obtain ⟨f, rfl⟩ := exists_eq_homogeneous ht
    refine fun m r => ⟨hsp r, fun hr hr' => ?_⟩
    let c := x r ^ k / x f ^ m
    have hr0 : fibreClass r ^ k ∈ fibreGrading Q d g θ (m * k) := by
      rw [mul_comm, ← smul_eq_mul]
      exact SetLike.pow_mem_graded k (GlModuleAlgebra.homogeneous_mem _ _ _ _ _)
    have hf0 : fibreClass f ^ m ∈ fibreGrading Q d g θ (m * k) :=
      SetLike.pow_mem_graded m (GlModuleAlgebra.homogeneous_mem _ _ _ _ _)
    obtain ⟨s, hs⟩ := exists_eq_homogeneous (sub_mem hr0 (Submodule.smul_mem _ c hf0))
    have hxs : x s = 0 := by
      have h := congrArg (evalPoint _ _ θ x hx) hs
      rw [map_sub, map_smul, map_pow, map_pow] at h
      simp only [evalPoint_homogeneous, Polynomial.monomial_pow, Polynomial.smul_monomial,
        mul_comm k, smul_eq_mul, c, div_mul_cancel₀ _ (pow_ne_zero m (hsp f hPt)), sub_self] at h
      exact (Polynomial.monomial_eq_zero_iff _ _).1 h.symm
    have hs' : fibreClass s ∈ (P' : ProjectiveSpectrum _).asHomogeneousIdeal.toIdeal :=
      not_not.1 fun h => hsp s h hxs
    have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ (hsp f hPt))
    have h : c • fibreClass f ^ m ∈ (P' : ProjectiveSpectrum _).asHomogeneousIdeal.toIdeal :=
      sub_eq_iff_comm.1 hs ▸ sub_mem (Ideal.pow_mem_of_mem _ hr' k hk) hs'
    refine hPt ((P' : ProjectiveSpectrum _).isPrime.mem_of_pow_mem m ?_)
    simpa only [inv_smul_smul₀ hc] using Submodule.smul_of_tower_mem _ c⁻¹ h

end Points

section Quotient

open ShortProofs.QuiverReduction

variable (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  (d : Q.I₀ → ℕ) (g : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ)

/-- The map to the affine quotient, the spectrum of the invariants of the fibre. -/
def toAffineQuotient :
    multiplicativeQuiverVariety Q d g θ ⟶ Spec (.of (fibreGrading Q d g θ 0)) :=
  Proj.toSpecZero _

/-- **The variety is proper over the affine quotient.** -/
theorem isProper_toAffineQuotient : IsProper (toAffineQuotient Q d g θ) := by
  have := finiteType_semiInvariantAlgebra Q d g θ
  exact inferInstanceAs (IsProper (Proj.toSpecZero (fibreGrading Q d g θ)))

/-- **For `θ = 0` it is the affine quotient.** -/
theorem isIso_toAffineQuotient : IsIso (toAffineQuotient Q d g 0) := by
  change IsIso (Proj.toSpecZero (fibreGrading Q d g 0))
  let σ := FramedLocusRing.action Q d
  let I := FramedLocusRing.fibreIdeal ℂ Q d g
  let t := σ.homogeneous I 0 1 (oneClass σ I)
  have ht : t ∈ fibreGrading Q d g 0 1 := GlModuleAlgebra.homogeneous_mem _ _ _ _ _
  have htn : ∀ n, (t ^ n).1 = Polynomial.X ^ n := fun n => by
    simp [t, GlModuleAlgebra.homogeneous, Polynomial.monomial_one_one_eq_X]
  let φ := HomogeneousLocalization.fromZeroRingHom (fibreGrading Q d g 0) (Submonoid.powers t)
  have hφ : Function.Bijective φ := by
    constructor
    · intro a b hab
      have h : Localization.mk a.1 1 = Localization.mk b.1 1 :=
        congrArg HomogeneousLocalization.val hab
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
      obtain ⟨⟨_, n, rfl⟩, h⟩ := h
      refine Subtype.ext (Subtype.ext ((Polynomial.monic_X_pow n).isRegular.left ?_))
      have h' := congrArg Subtype.val h
      simp only [OneMemClass.coe_one, one_mul, MulMemClass.coe_mul, htn] at h'
      exact h'
    · intro x
      obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _ ht x
      obtain ⟨z, rfl⟩ := exists_eq_homogeneous ha
      have h0 : z.1 ∈ σ.semiInvariants I 0 0 := semiInvariants_zero_eq σ I _ 0 ▸ z.2
      have key : t ^ n * σ.homogeneous I 0 0 ⟨z, h0⟩ = σ.homogeneous I 0 (n • 1) z := by
        refine Subtype.ext ?_
        rw [MulMemClass.coe_mul, htn]
        refine (Polynomial.X_pow_mul_monomial _ _ _).trans ?_
        rw [zero_add]
        simp [GlModuleAlgebra.homogeneous]
      exact ⟨⟨_, GlModuleAlgebra.homogeneous_mem σ I 0 0 ⟨z, h0⟩⟩,
        HomogeneousLocalization.val_injective _ (Localization.mk_eq_mk_iff.2
          (Localization.r_of_eq (key.trans (one_mul _).symm)))⟩
  have h1 : IsIso (Proj.awayι (fibreGrading Q d g 0) t ht one_pos) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _
      ((Proj.opensRange_awayι _ _ _ _).trans (basicOpen_oneClass _ _))
  have h2 : IsIso (Proj.awayι (fibreGrading Q d g 0) t ht one_pos ≫
      Proj.toSpecZero (fibreGrading Q d g 0)) := by
    rw [Proj.awayι_toSpecZero]
    have := (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom (R := fibreGrading Q d g 0 0)
      (S := HomogeneousLocalization.Away (fibreGrading Q d g 0) t) φ)).2 hφ
    infer_instance
  exact IsIso.of_isIso_comp_left (Proj.awayι (fibreGrading Q d g 0) t ht one_pos) _

end Quotient

section Arrow

variable {g : Fin 2 → ℂ}

/-- The points of the fibre over `g` of an arrow between lines: `1 + x y` is `g 0`. -/
theorem arrow_fibre_iff (hg : g 0 * g 1 = 1) (x : FramedLocusRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ] ℂ) :
    (∀ z ∈ FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g, x z = 0) ↔
      1 + x (FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) 0 0) *
        x (FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0) = g 0 := by
  let μ : Fin 2 → ℂ := fun v => x (FramedLocusRing.momentMap ℂ oneArrow (fun _ => 1) v 0 0)
  obtain ⟨h0, h1⟩ := HamiltonianLocusSanity.momentMap_arrow (k := ℂ) fun _ => 1
  replace h0 : μ 0 = 1 + x arrowReverse * x arrowCoord := by
    simpa [Matrix.mul_apply] using congrArg x (congrFun (congrFun h0 (0 : Fin 1)) (0 : Fin 1))
  replace h1 : μ 1 * (1 + x arrowCoord * x arrowReverse) = 1 := by
    simpa [Matrix.mul_apply] using congrArg x (congrFun (congrFun h1 (0 : Fin 1)) (0 : Fin 1))
  have hv : (∀ v, (FramedLocusRing.momentMap ℂ oneArrow (fun _ => 1) v).map x =
      Matrix.diagonal fun _ => algebraMap ℂ ℂ (g v)) ↔ ∀ v, μ v = g v := by
    refine forall_congr' fun v => ⟨fun h => ?_, fun h => Matrix.ext fun i j => ?_⟩
    · simpa using congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1)
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
      simpa using h
  rw [HamiltonianLocusSanity.fibre_points (Q := oneArrow) (d := fun _ => 1) g x, hv,
    Fin.forall_fin_two, h0, mul_comm (x arrowReverse)]
  refine and_iff_left_of_imp fun h => ?_
  rw [h] at h1
  exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hg) (h1.trans (by rw [mul_comm, hg]))

/-- For `θ = (1, -1)` the coordinate `x` of an arrow between lines is of degree one and of no
other. -/
theorem arrow_algebra (hg : g 0 * g 1 = 1) (m : ℕ) :
    Polynomial.monomial m (Ideal.Quotient.mk (FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g)
        (FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) 0 0)) ∈
      (FramedLocusRing.action oneArrow fun _ => 1).semiInvariantAlgebra
        (FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g) (![1, -1] : Fin 2 → ℤ) ↔ m = 1 := by
  have h1 := ReductionSanity.natural_semiInvariant
    (FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g) _ _
    (HamiltonianLocusSanity.action_natural (Q := oneArrow) (d := fun _ => 1))
  refine ⟨fun h => ?_, by rintro rfl; exact (GlModuleAlgebra.homogeneous _ _ _ 1 ⟨_, h1⟩).2⟩
  by_contra hm
  have h' := h m
  rw [Polynomial.coeff_monomial, if_pos rfl] at h'
  obtain ⟨x, ha, hb⟩ := HamiltonianLocusSanity.exists_arrow_point 1 (g 0 - 1)
    (by simpa using left_ne_zero_of_mul_eq_one hg)
  exact one_ne_zero (ha.symm.trans ((arrow_fibre_iff hg x).2 (by rw [ha, hb]; ring) _
    (arrowCoord_mem_of_class (by simpa using hm) h')))

/-- For `θ = (1, -1)` the variety of an arrow between lines is one point. -/
theorem arrow_variety (hg : g 0 * g 1 = 1) :
    Subsingleton (multiplicativeQuiverVariety oneArrow (fun _ => 1) g (![1, -1] : Fin 2 → ℤ)) ∧
      Nonempty (multiplicativeQuiverVariety oneArrow (fun _ => 1) g (![1, -1] : Fin 2 → ℤ)) := by
  obtain ⟨x, ha, hb⟩ := HamiltonianLocusSanity.exists_arrow_point 1 (g 0 - 1)
    (by simpa using left_ne_zero_of_mul_eq_one hg)
  obtain ⟨h1, h2, -⟩ := proj_isPoint
    ⟨arrowCoord, ReductionSanity.natural_semiInvariant
      (FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g) _ _
      (HamiltonianLocusSanity.action_natural (Q := oneArrow) (d := fun _ => 1))⟩
    (fun k z hz => arrow_semiInvariants (left_ne_zero_of_mul_eq_one hg) k hz) x
    ((arrow_fibre_iff hg x).2 (by rw [ha, hb]; ring)) (by simp [ha])
  exact ⟨h1, h2⟩

end Arrow

section Loop

/-- A scheme whose functions map isomorphically onto a ring `R` is `Spec R`, if it is affine. -/
theorem nonempty_iso_Spec {X : Scheme.{0}} (hX : IsAffineOpen (⊤ : X.Opens)) {R : Type}
    [CommRing R] (e : Γ(X, ⊤) ≃+* R) : Nonempty (X ≅ Spec (.of R)) := by
  have : IsAffine (⊤ : X.Opens) := hX
  have : IsAffine X := .of_isIso X.topIso.inv
  exact ⟨X.isoSpec ≪≫ (Scheme.Spec.mapIso e.toCommRingCatIso.op).symm⟩

/-- For a loop on a line the moment map is one. -/
theorem loop_fibreIdeal : FramedLocusRing.fibreIdeal ℂ oneLoop (fun _ => 1) 1 = ⊥ := by
  refine (Submodule.span_eq_bot).2 ?_
  rintro _ ⟨v, i, j, rfl⟩
  obtain rfl : v = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ v 0
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  have hu := (HamiltonianLocusSanity.isUnit_composites (k := ℂ) (Q := oneLoop)
    (d := fun _ => 1) 0).2
  have h := congrFun (congrFun (HamiltonianLocusSanity.momentMap_loop (k := ℂ) 1) 0) 0
  simp [Matrix.mul_apply] at h hu ⊢
  refine sub_eq_zero.2 (hu.mul_left_cancel (h.trans ?_))
  rw [mul_one, mul_comm]

/-- For `θ = 0` all functions on it are semi-invariants. -/
theorem loop_semiInvariants (I : Ideal (FramedLocusRing ℂ oneLoop fun _ => 1)) (m : ℕ) :
    (FramedLocusRing.action oneLoop fun _ => 1).semiInvariants I (0 : Fin 1 → ℤ) m = Set.univ := by
  refine Set.eq_univ_of_forall fun z v => ⟨fun μ => ?_, fun p => p.elim0⟩
  obtain rfl : v = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ v 0
  let D := vertexDerivation (FramedLocusRing.action oneLoop fun _ => 1) (0 : Fin 1)
    (lieAlgebra.h _ ℂ μ)
  have h : D.toLinearMap = 0 := locus_derivation_eq_zero (AlgHom.id ℂ _) _
    (fun a b => (D.leibniz a b).trans (by simp [mul_comm])) fun x i j => by
      refine ((HamiltonianLocusSanity.action_natural (Q := oneLoop) (d := fun _ => 1)).act_h
        (0 : Fin 1) x i j μ).trans ?_
      obtain rfl : i = j := @Subsingleton.elim (Fin 1) _ i j
      rcases x with e | e <;> simp [vertexWeight]
  have h0 : D z - ((m : ℂ) * (μ fun _ => 0 : ℤ)) • z = 0 := by
    rw [show D z = 0 from LinearMap.congr_fun h z, show (fun _ : Fin 1 => (0 : ℤ)) = 0 from rfl]
    simp
  exact h0 ▸ I.zero_mem

/-- **For a loop on a line and `θ = 0` the variety over one is `M_fr(Q, d)°` itself**: the pairs
`(x, y)` with `1 + x y ≠ 0`. -/
theorem loop_variety :
    Nonempty (multiplicativeQuiverVariety oneLoop (fun _ => 1) 1 (0 : Fin 1 → ℤ) ≅
      Spec (.of (FramedLocusRing ℂ oneLoop fun _ => 1))) := by
  obtain ⟨hX, τ, hτ, hr⟩ := variety_zero_affine_quotient (Q := oneLoop) (d := fun _ => 1) 1
  refine nonempty_iso_Spec hX ((RingEquiv.ofBijective τ ⟨hτ, fun z => ?_⟩).trans
    ((Ideal.quotEquivOfEq loop_fibreIdeal).trans (RingEquiv.quotientBot _)))
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact hr.ge ⟨z, (loop_semiInvariants _ 0).ge (Set.mem_univ z), rfl⟩

end Loop

section Lines

variable {n : ℕ}

/-- The quiver with `n` arrows from one vertex to another. -/
abbrev arrows (n : ℕ) : SourceTargetQuiver := ⟨Fin 2, Fin n, fun _ => 0, fun _ => 1⟩

/-- The coordinate of an arrow, between lines. -/
abbrev lineX (e : Fin n) : FramedLocusRing ℂ (arrows n) (fun _ => 1) :=
  FramedLocusRing.gen ℂ (arrows n) (fun _ => 1) (.inl e) 0 0

/-- The coordinate of its reverse. -/
abbrev lineY (e : Fin n) : FramedLocusRing ℂ (arrows n) (fun _ => 1) :=
  FramedLocusRing.gen ℂ (arrows n) (fun _ => 1) (.inr e) 0 0

/-- The coordinate of an arrow has degree one. -/
abbrev lineClass (e : Fin n) : (FramedLocusRing.action (arrows n) fun _ => 1).semiInvariants
    (FramedLocusRing.fibreIdeal ℂ (arrows n) (fun _ => 1) 1) (![1, -1] : Fin 2 → ℤ) 1 :=
  ⟨lineX e, ShortProofs.QuiverSections.natural_coord_semiInvariant
    (HamiltonianLocusSanity.action_natural (d := fun _ => 1)) e _⟩

/-- **For `n` arrows between lines over one and `θ = (1, -1)` the representations of the arrows
alone form a projective space**: two of them have one point in the variety exactly when they are
proportional. -/
theorem lines_point_eq_iff {x y : FramedLocusRing ℂ (arrows n) (fun _ => 1) →ₐ[ℂ] ℂ}
    (hx : ∀ z ∈ FramedLocusRing.fibreIdeal ℂ (arrows n) (fun _ => 1) 1, x z = 0)
    (hy : ∀ z ∈ FramedLocusRing.fibreIdeal ℂ (arrows n) (fun _ => 1) 1, y z = 0)
    (hx' : ∀ e, x (lineY e) = 0) (hy' : ∀ e, y (lineY e) = 0) {e e' : Fin n}
    (he : x (lineX e) ≠ 0) (he' : y (lineX e') ≠ 0)
    {P P' : multiplicativeQuiverVariety (arrows n) (fun _ => 1) 1 (![1, -1] : Fin 2 → ℤ)}
    (hP : IsPointOf P x) (hP' : IsPointOf P' y) :
    P = P' ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ i, y (lineX i) = c * x (lineX i) := by
  rw [hP.unique (isPointOf_pointOf hx one_pos (lineClass e) he),
    hP'.unique (isPointOf_pointOf hy one_pos (lineClass e') he')]
  refine pointOf_eq_iff.trans ⟨fun h => ?_, fun ⟨c, hc, h⟩ k z hz =>
    eq_zero_iff_of_proportional hc h hx' hy' hz⟩
  have key : ∀ i, y (lineX i) = y (lineX e) / x (lineX e) * x (lineX i) := by
    intro i
    have hs := GlModuleAlgebra.add_semiInvariant _ _ _
      (GlModuleAlgebra.smul_semiInvariant _ _ _ (x (lineX e)) (lineClass i).2)
      (GlModuleAlgebra.smul_semiInvariant _ _ _ (-x (lineX i)) (lineClass e).2)
    have h' := (h 1 _ hs).1 (by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h'
    rw [div_mul_eq_mul_div, eq_div_iff he]
    linear_combination h'
  refine ⟨_, fun h0 => he' ?_, key⟩
  rw [key, h0, zero_mul]

/-- So two arrows give more than one point, where one arrow gives a single one. -/
theorem two_arrows_variety : Nontrivial (multiplicativeQuiverVariety (arrows 2) (fun _ => 1) 1
    (![1, -1] : Fin 2 → ℤ)) := by
  have hex : ∀ a : Fin 2 → ℂ, ∃ x : FramedLocusRing ℂ (arrows 2) (fun _ => 1) →ₐ[ℂ] ℂ,
      (∀ e, x (lineX e) = a e) ∧ (∀ e, x (lineY e) = 0) ∧
        ∀ z ∈ FramedLocusRing.fibreIdeal ℂ (arrows 2) (fun _ => 1) 1, x z = 0 := fun a => by
    obtain ⟨x, h, h', hI⟩ := exists_representation (Q := arrows 2) (d := fun _ => 1) (B := ℂ)
      fun e => Matrix.of fun _ _ => a e
    exact ⟨x, fun e => h e (0 : Fin 1) (0 : Fin 1), fun e => h' e (0 : Fin 1) (0 : Fin 1), hI⟩
  obtain ⟨x, hx, hx', hxI⟩ := hex ![1, 0]
  obtain ⟨y, hy, hy', hyI⟩ := hex ![0, 1]
  have h0 : x (lineX 0) ≠ 0 := by simp [hx]
  have h1 : y (lineX 1) ≠ 0 := by simp [hy]
  refine ⟨_, _, (lines_point_eq_iff hxI hyI hx' hy' h0 h1
    (isPointOf_pointOf hxI one_pos (lineClass 0) h0)
    (isPointOf_pointOf hyI one_pos (lineClass 1) h1)).not.2 ?_⟩
  rintro ⟨c, -, h⟩
  simpa [hx, hy] using h 1

end Lines

/-- The algebra sees more of `GL₂` than its torus: for an arrow between planes the determinant
has degree one, and the product of the diagonal entries, of the same weights, has not. -/
theorem planes_algebra :
    let σ := FramedLocusRing.action oneArrow fun _ => 2
    let I := FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 2) 1
    let x : Fin 2 → Fin 2 → FramedLocusRing ℂ oneArrow fun _ => 2 :=
      FramedLocusRing.gen ℂ oneArrow (fun _ => 2) (.inl 0)
    Polynomial.monomial 1 (Ideal.Quotient.mk I (x 0 0 * x 1 1 - x 0 1 * x 1 0)) ∈
        σ.semiInvariantAlgebra I (![1, -1] : Fin 2 → ℤ) ∧
      Polynomial.monomial 1 (Ideal.Quotient.mk I (x 0 0 * x 1 1)) ∉
        σ.semiInvariantAlgebra I (![1, -1] : Fin 2 → ℤ) := by
  intro σ I x
  obtain ⟨h, h'⟩ := ReductionSanity.natural_det I _ _
    (HamiltonianLocusSanity.action_natural (Q := oneArrow) (d := fun _ => 2))
  have key := fibre_monomial_mem_iff (Q := oneArrow) (d := fun _ => 2) 1 (![1, -1] : Fin 2 → ℤ) 1
  refine ⟨(key _).2 h, fun hmem => ?_⟩
  obtain ⟨y, hy, -, hI⟩ := exists_representation (Q := oneArrow) (d := fun _ => 2) (B := ℂ)
    fun _ => !![1, 1; 0, 1]
  have h1 := hI _ (h' ((key _).1 hmem))
  rw [map_mul, hy, hy] at h1
  simp at h1

end QuantumGroup.VarietySanity

end
