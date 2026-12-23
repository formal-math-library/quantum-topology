import Canon.RepresentationTheory.Smooth.Coefficient
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.PID
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span

open CategoryTheory

universe u

section Congruence

/-- `-1 ≡ 1 mod 2`, so `-1 ∈ GL_2(ℤ)` lies in the congruence subgroup of level `2`.
Catalogue: rt-def-congruence-subgroup. -/
theorem neg_one_mem_congruenceSubgroup_two :
    (-1 : GL (Fin 2) ℤ) ∈
      Matrix.GeneralLinearGroup.congruenceSubgroup (Fin 2) (Ideal.span {(2 : ℤ)}) := by
  have h2 : Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (-1) = Ideal.Quotient.mk _ 1 := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; omega
  rw [Matrix.GeneralLinearGroup.congruenceSubgroup, MonoidHom.mem_ker]
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [Matrix.GeneralLinearGroup.map_apply]
  by_cases hij : i = j
  · subst hij; simpa using h2
  · simp [Matrix.one_apply_ne hij]

/-- `-1 ∈ GL_2(ℤ)` has determinant `1` and is central, but `-1 ≢ 1 mod 3`: it is not in the
congruence subgroup of level `3`.
Catalogue: rt-def-congruence-subgroup. -/
theorem neg_one_not_mem_congruenceSubgroup_three :
    (-1 : GL (Fin 2) ℤ) ∉
      Matrix.GeneralLinearGroup.congruenceSubgroup (Fin 2) (Ideal.span {(3 : ℤ)}) := by
  intro h
  rw [Matrix.GeneralLinearGroup.congruenceSubgroup, MonoidHom.mem_ker] at h
  have h00 := congrArg
    (fun g : GL (Fin 2) (ℤ ⧸ Ideal.span {(3 : ℤ)}) => g.val 0 0) h
  simp only [Matrix.GeneralLinearGroup.map_apply, Units.val_neg, Units.val_one, Matrix.neg_apply,
    Matrix.one_apply_eq] at h00
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {(3 : ℤ)})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at h00
  omega

/-- `GL_2` as a functor of points `CommRingCat ⥤ GrpCat`. -/
noncomputable def glTwoFunctor : CommRingCat.{0} ⥤ GrpCat.{0} where
  obj R := GrpCat.of (GL (Fin 2) R)
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map f.hom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Matrix.GeneralLinearGroup.ext fun _ _ => rfl)
  map_comp _ _ :=
    GrpCat.hom_ext (MonoidHom.ext fun _ => Matrix.GeneralLinearGroup.ext fun _ _ => rfl)

/-- For the functor `GL_2`, the functorial congruence subgroup is the matrix one.
Catalogue: rt-def-congruence-subgroup. -/
theorem congruenceSubgroup_glTwoFunctor (I : Ideal ℤ) :
    glTwoFunctor.congruenceSubgroup (CommRingCat.of ℤ) I =
      Matrix.GeneralLinearGroup.congruenceSubgroup (Fin 2) I :=
  rfl

/-- Level `⊥` (`R → R/0` an isomorphism): the congruence subgroup is trivial, for every
group-valued functor `G`.
Catalogue: rt-def-congruence-subgroup. -/
theorem congruenceSubgroup_bot (G : CommRingCat.{u} ⥤ GrpCat.{u}) (R : CommRingCat.{u}) :
    G.congruenceSubgroup R ⊥ = ⊥ := by
  have hf : CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal R)) ≫
      CommRingCat.ofHom (RingEquiv.quotientBot R).toRingHom = 𝟙 R := by
    ext x; exact RingEquiv.quotientBot_mk x
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  have h1 : (G.map (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal R))) ≫
      G.map (CommRingCat.ofHom (RingEquiv.quotientBot R).toRingHom)).hom x = x := by
    rw [← G.map_comp, hf]
    exact (congrArg (fun φ => GrpCat.Hom.hom φ x) (G.map_id R)).trans rfl
  have h2 : (G.map (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal R))) ≫
      G.map (CommRingCat.ofHom (RingEquiv.quotientBot R).toRingHom)).hom x =
      (G.map (CommRingCat.ofHom (RingEquiv.quotientBot R).toRingHom)).hom
        ((G.map (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal R)))).hom x) := rfl
  rw [← h1, h2, MonoidHom.mem_ker.1 hx, map_one]

end Congruence

section Hecke

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- The unit `1_K` of `H(G, K)` acts as the identity on `V^K` (`vol(K) = 1`).
Catalogue: rt-con-convolution-action-h-k-space-k-invariant-vectors. -/
theorem heckeAct_indicator_self (ρ : Representation k G V) (K : Subgroup G) (v : V)
    (hv : ∀ g ∈ K, ρ g v = v) : ρ.heckeAct K ((K : Set G).indicator 1) v = v := by
  unfold Representation.heckeAct
  rw [finsum_eq_single _ ((1 : G) : G ⧸ K)]
  · obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K (1 : G)
    rw [hh, one_mul, Set.indicator_of_mem h.2, Pi.one_apply, one_smul, hv h h.2]
  · intro y hy
    have hyK : y.out ∉ K := fun hk => hy (by
      rw [← QuotientGroup.out_eq' y, QuotientGroup.eq]; simpa using hk)
    rw [Set.indicator_of_notMem hyK, zero_smul]

/-- For `K = 1` the Hecke action is the group-algebra action `f ⋆ v = Σ_g f(g) π(g) v`.
Catalogue: rt-con-convolution-action-h-k-space-k-invariant-vectors. -/
theorem heckeAct_bot (ρ : Representation k G V) (f : G → k) (v : V) :
    ρ.heckeAct ⊥ f v = ∑ᶠ g, f g • ρ g v := by
  rw [← finsum_comp_equiv (QuotientGroup.quotientBot (G := G)).toEquiv]
  refine finsum_congr fun y => ?_
  have hy : y.out = QuotientGroup.quotientBot y := by
    conv_rhs => rw [← QuotientGroup.out_eq' y]
    rfl
  rw [hy]
  rfl

/-- In the regular representation of `ℤ/3` (`K = 1`), `δ_a ⋆ δ_1 = δ_a` for the generator `a`:
the action is `∫ f(h) π(h)`, not `∫ f(h⁻¹) π(h)` (which gives `δ_{a⁻¹} ≠ δ_a`).
Catalogue: rt-con-convolution-action-h-k-space-k-invariant-vectors. -/
theorem heckeAct_regular_generator :
    (Representation.ofMulAction ℚ (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))).heckeAct ⊥
      (({Multiplicative.ofAdd 1} : Set (Multiplicative (ZMod 3))).indicator 1)
      (MonoidAlgebra.single 1 1) = MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 := by
  rw [heckeAct_bot, finsum_eq_single _ (Multiplicative.ofAdd (1 : ZMod 3))]
  · rw [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, one_smul, Representation.ofMulAction_single,
      smul_eq_mul, mul_one]
  · intro g hg
    rw [Set.indicator_of_notMem (fun h => hg (Set.mem_singleton_iff.1 h)), zero_smul]

end Hecke

section Coefficient

/-- On a finite-dimensional space the finite-rank trace is Mathlib's trace.
Catalogue: rt-def-matrix-coefficient-admissible-representation. -/
theorem finiteRankTrace_eq_trace {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T : Module.End k V) :
    T.finiteRankTrace = LinearMap.trace k V T :=
  LinearMap.trace_restrict_eq_of_forall_mem _ T (LinearMap.mem_range_self T)

/-- The rank-one projection `x ↦ x(0) δ_0` of the infinite-dimensional `ℕ →₀ ℚ`. -/
noncomputable def projZero : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lsingle 0 ∘ₗ Finsupp.lapply 0

/-- The rank-one projection of the infinite-dimensional space `ℕ →₀ ℚ` has trace `1` (Mathlib's
`LinearMap.trace` is `0` there).
Catalogue: rt-def-matrix-coefficient-admissible-representation. -/
theorem finiteRankTrace_projZero : projZero.finiteRankTrace = 1 := by
  have hr : LinearMap.range projZero = ℚ ∙ Finsupp.single 0 1 := by
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton, projZero, LinearMap.comp_apply,
      Finsupp.lsingle_apply, Finsupp.lapply_apply]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y 0, Finsupp.smul_single_one _ _⟩
    · rintro ⟨a, rfl⟩; exact ⟨Finsupp.single 0 a, by simp⟩
  have hfin : Module.finrank ℚ (LinearMap.range projZero) = 1 := by
    rw [hr]; exact finrank_span_singleton (by simp)
  have : Module.Finite ℚ (LinearMap.range projZero) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact Nat.one_pos)
  have hid : projZero.restrict (fun x _ => LinearMap.mem_range_self projZero x) =
      LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    obtain ⟨y, hy⟩ := x.2
    rw [LinearMap.coe_restrict_apply, LinearMap.id_apply, ← hy]
    simp [projZero]
  unfold LinearMap.finiteRankTrace
  rw [hid, LinearMap.trace_id, hfin, Nat.cast_one]

/-- The one-dimensional representation of `ℚˣ` on `ℚ` by multiplication. -/
noncomputable def unitsScalar : Representation ℚ ℚˣ ℚ where
  toFun g := (g : ℚ) • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := LinearMap.ext_ring (by simp [mul_comm])

/-- `f_1(2) = Tr(π(2)) = 2` for `π` the multiplication character of `ℚˣ`: the coefficient is
taken at `g`, not at `g⁻¹` (which would give `1/2`).
Catalogue: rt-def-matrix-coefficient-admissible-representation. -/
theorem coefficient_unitsScalar_two :
    unitsScalar.coefficient 1 (Units.mk0 2 two_ne_zero) = 2 := by
  rw [Representation.coefficient, finiteRankTrace_eq_trace]
  have h : (1 : Module.End ℚ ℚ) ∘ₗ unitsScalar (Units.mk0 2 two_ne_zero) =
      (2 : ℚ) • LinearMap.id :=
    LinearMap.ext_ring (by simp [unitsScalar])
  rw [h, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- On the trivial representation on the infinite-dimensional `ℕ →₀ ℚ`, the coefficient of the
rank-one projection is the constant `1`, not `0`.
Catalogue: rt-def-matrix-coefficient-admissible-representation. -/
theorem coefficient_trivial_projZero (g : ℚˣ) :
    (Representation.trivial ℚ ℚˣ (ℕ →₀ ℚ)).coefficient projZero g = 1 := by
  show (projZero ∘ₗ LinearMap.id).finiteRankTrace = 1
  rw [LinearMap.comp_id]
  exact finiteRankTrace_projZero

end Coefficient
