import Canon.RepresentationTheory.Endoscopy.AffineSpringer
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Topology.Instances.Rat

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry
open scoped Pointwise TensorProduct

namespace AffineSpringerSanity

section Fibre

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- `Ad(G(Ō_v))` preserves `g(Ō_v) ⊆ g(F̄_v)`. -/
theorem arc_smul_mem_arcLieLattice (a : ArcGroup k H R) {X : LinearForms k H (LaurentSeries R)}
    (hX : X ∈ arcLieLattice k H R) :
    (ArcGroup.toLoopGroup k H R a • toConv X).ofConv ∈ arcLieLattice k H R := by
  obtain ⟨Y, rfl⟩ := hX
  refine ⟨(a • toConv Y).ofConv, ?_⟩
  show (LaurentSeries.ofPowerSeriesAlgHom k R).toLinearMap ∘ₗ
      (Points.toConvLinear k H (PowerSeries R) a * toConv Y *
        Points.toConvLinear k H (PowerSeries R) a⁻¹).ofConv = _
  simp only [LinearMap.algHom_comp_convMul_distrib, toConv_ofConv]
  rfl

/-- `M_v(γ)` is well defined on cosets: `[g] ∈ M_v(γ)` iff `ad(g)⁻¹γ ∈ g(Ō_v)` for the given `g`.
Catalogue: nt-def-affine-springer-fiber-2. -/
theorem mk_mem_affineSpringerFiber_iff (γ : lieAlgebra k H (LaurentSeries R))
    (g : LoopGroup k H R) :
    (QuotientGroup.mk g : AffineGrassmannian k H R) ∈ affineSpringerFiber k H R γ ↔
      (g⁻¹ • toConv γ.1).ofConv ∈ arcLieLattice k H R := by
  refine ⟨fun ⟨g', hg', h⟩ => ?_, fun h => ⟨g, rfl, h⟩⟩
  obtain ⟨a, ha⟩ := QuotientGroup.eq.mp hg'
  have hg : g = g' * ArcGroup.toLoopGroup k H R a := by rw [ha, mul_inv_cancel_left]
  rw [hg, mul_inv_rev, mul_smul, ← map_inv (ArcGroup.toLoopGroup k H R) a]
  simpa only [toConv_ofConv] using arc_smul_mem_arcLieLattice k H R a⁻¹ h

/-- The base point `[1]` lies in `M_v(γ)` iff `γ ∈ g(Ō_v)`.
Catalogue: nt-def-affine-springer-fiber-2. -/
theorem one_mem_affineSpringerFiber_iff (γ : lieAlgebra k H (LaurentSeries R)) :
    (QuotientGroup.mk 1 : AffineGrassmannian k H R) ∈ affineSpringerFiber k H R γ ↔
      γ.1 ∈ arcLieLattice k H R := by
  have := mk_mem_affineSpringerFiber_iff k H R γ 1
  rwa [inv_one, one_smul, ofConv_toConv] at this

/-- For commutative `G` (torus case), `M_v(γ)` is all of `Gr` if `γ` is integral, empty otherwise.
Catalogue: nt-def-affine-springer-fiber-2. -/
theorem mem_affineSpringerFiber_iff_of_isCocomm [Coalgebra.IsCocomm k H]
    (γ : lieAlgebra k H (LaurentSeries R)) (x : AffineGrassmannian k H R) :
    x ∈ affineSpringerFiber k H R γ ↔ γ.1 ∈ arcLieLattice k H R := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have h : g⁻¹ • toConv γ.1 = toConv γ.1 := by
    show Points.toConvLinear k H (LaurentSeries R) g⁻¹ * toConv γ.1 *
      Points.toConvLinear k H (LaurentSeries R) g⁻¹⁻¹ = toConv γ.1
    rw [mul_comm (Points.toConvLinear k H (LaurentSeries R) g⁻¹), mul_assoc, ← map_mul,
      mul_inv_cancel, map_one, mul_one]
  rw [mk_mem_affineSpringerFiber_iff, h, ofConv_toConv]

/-- `g ∈ T•(F̄_v)` iff `g` commutes with `γ` in the distribution algebra.
Catalogue: nt-con-the-unramified-maximal-torus-t-attached-to-0-and-its-root-sy. -/
theorem mem_loopCentralizer_iff (γ : lieAlgebra k H (LaurentSeries R)) (g : LoopGroup k H R) :
    g ∈ loopCentralizer k H R γ ↔ Points.toConvLinear k H (LaurentSeries R) g * toConv γ.1 =
      toConv γ.1 * Points.toConvLinear k H (LaurentSeries R) g := by
  set L := Points.toConvLinear k H (LaurentSeries R)
  change L g * toConv γ.1 * L g⁻¹ = toConv γ.1 ↔ _
  constructor
  · intro h
    calc L g * toConv γ.1 = L g * toConv γ.1 * L g⁻¹ * L g := by
          rw [mul_assoc _ (L g⁻¹), ← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = toConv γ.1 * L g := by rw [h]
  · intro h
    rw [h, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- `a ∈ I_γ(Ō_v)` iff `a ∈ G(Ō_v)` fixes `γ` under the adjoint action, `Ad(a)γ = γ`.
Catalogue: nt-con-the-unramified-maximal-torus-t-attached-to-0-and-its-root-sy. -/
theorem mem_arcCentralizer_iff (γ : lieAlgebra k H (LaurentSeries R)) (a : ArcGroup k H R) :
    a ∈ arcCentralizer k H R γ ↔ ArcGroup.toLoopGroup k H R a • toConv γ.1 = toConv γ.1 :=
  Subgroup.mem_comap.trans MulAction.mem_stabilizer_iff

/-- For commutative `G` the centraliser of any `γ` is all of `G(F̄_v)`.
Catalogue: nt-con-the-unramified-maximal-torus-t-attached-to-0-and-its-root-sy. -/
theorem loopCentralizer_eq_top_of_isCocomm [Coalgebra.IsCocomm k H]
    (γ : lieAlgebra k H (LaurentSeries R)) : loopCentralizer k H R γ = ⊤ :=
  eq_top_iff.mpr fun g _ => (mem_loopCentralizer_iff k H R γ g).mpr (mul_comm _ _)

/-- A commutative `G` has no roots: `Σ = ∅` for every root decomposition (`R` a domain).
Catalogue: nt-con-the-unramified-maximal-torus-t-attached-to-0-and-its-root-sy. -/
theorem isEmpty_root_of_isCocomm [Coalgebra.IsCocomm k H] [IsDomain R]
    (γ : lieAlgebra k H (LaurentSeries R)) (Φ : RootDecomposition k H R γ) : IsEmpty Φ.Root := by
  refine ⟨fun α => ?_⟩
  have h := Φ.bracket_rootVector α
  rw [mul_comm (toConv γ.1), sub_self] at h
  have h' : HahnSeries.ofPowerSeries ℤ R (Φ.eigenvalue α) • (Φ.rootVector α).1 = 0 :=
    (congrArg ofConv h).symm
  rcases smul_eq_zero.mp h' with h1 | h1
  · exact Φ.eigenvalue_ne_zero α
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by rw [h1, map_zero]))
  · exact Φ.rootVector_ne_zero α (Subtype.ext h1)

/-- `r_a(α) = 0` iff `dα(γ)` is a unit of `Ō_v` (nonzero modulo `ϖ`).
Catalogue: nt-def-goresky-kottwitz-macpherson-root-valuation-function. -/
theorem rootValuation_eq_zero_iff {γ : lieAlgebra k H (LaurentSeries R)}
    (Φ : RootDecomposition k H R γ) (α : Φ.Root) :
    Φ.rootValuation α = 0 ↔ (Φ.eigenvalue α).constantCoeff ≠ 0 := by
  rw [RootDecomposition.rootValuation, ENat.toNat_eq_zero, PowerSeries.order_eq_top,
    or_iff_left (Φ.eigenvalue_ne_zero α), ← not_iff_not, not_not,
    ← PowerSeries.one_le_order_iff_constCoeff_eq_zero, Order.one_le_iff_ne_zero]

/-- `r_a(α)` is the `ϖ`-adic valuation of `dα(γ)`.
Catalogue: nt-def-goresky-kottwitz-macpherson-root-valuation-function. -/
theorem coe_rootValuation {γ : lieAlgebra k H (LaurentSeries R)}
    (Φ : RootDecomposition k H R γ) (α : Φ.Root) :
    (Φ.rootValuation α : ℕ∞) = (Φ.eigenvalue α).order :=
  PowerSeries.coe_toNat_order (Φ.eigenvalue_ne_zero α)

/-- Roots are listed once: two indices with the same root vector are equal (`R` nontrivial).
Catalogue: nt-con-the-unramified-maximal-torus-t-attached-to-0-and-its-root-sy. -/
theorem rootVector_injective [Nontrivial R] {γ : lieAlgebra k H (LaurentSeries R)}
    (Φ : RootDecomposition k H R γ) : Function.Injective Φ.rootVector := by
  classical
  intro α β hαβ
  by_contra hne
  have h0 : toConv (0 : lieAlgebra k H (LaurentSeries R)).1 = 0 := by
    rw [ZeroMemClass.coe_zero, toConv_zero]
  have hdec : ∀ δ, (Φ.rootVector δ).1 = (0 : lieAlgebra k H (LaurentSeries R)).1 +
      ∑ ε, (Pi.single δ 1 : Φ.Root → LaurentSeries R) ε • (Φ.rootVector ε).1 := fun δ => by
    simp only [ZeroMemClass.coe_zero, zero_add, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨p, -, huniq⟩ := Φ.span (Φ.rootVector α)
  have h1 := huniq (0, Pi.single α 1) ⟨by rw [h0, mul_zero, zero_mul], hdec α⟩
  have h2 := huniq (0, Pi.single β 1) ⟨by rw [h0, mul_zero, zero_mul], hαβ ▸ hdec β⟩
  have h3 := congrArg (fun q => q.2 α) (h1.trans h2.symm)
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h3
  exact one_ne_zero h3

open Classical in
/-- The decomposition runs over `F̄_v`: `c Y_α` is `0 + c Y_α` for every `c ∈ F̄_v`, integral or not
(false for the `Ō_v`-lattice law, which admits only `X ∈ g(Ō_v)` and `c_α ∈ Ō_v`).
Catalogue: nt-con-the-unramified-maximal-torus-t-attached-to-0-and-its-root-sy. -/
theorem span_smul_rootVector {γ : lieAlgebra k H (LaurentSeries R)}
    (Φ : RootDecomposition k H R γ) (α : Φ.Root) (c : LaurentSeries R)
    (p : lieAlgebra k H (LaurentSeries R) × (Φ.Root → LaurentSeries R))
    (hp : toConv γ.1 * toConv p.1.1 = toConv p.1.1 * toConv γ.1 ∧
      (c • Φ.rootVector α).1 = p.1.1 + ∑ β, p.2 β • (Φ.rootVector β).1) :
    p = (0, Pi.single α c) := by
  obtain ⟨q, -, huniq⟩ := Φ.span (c • Φ.rootVector α)
  refine (huniq p hp).trans (huniq (0, Pi.single α c) ⟨?_, ?_⟩).symm
  · rw [ZeroMemClass.coe_zero, toConv_zero, mul_zero, zero_mul]
  · simp only [ZeroMemClass.coe_zero, zero_add, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, SetLike.val_smul]

open Classical in
/-- A root coefficient need not be integral: in `ϖ⁻¹ Y_α = X₀ + ∑ c_β Y_β` the coefficient
`c_α = ϖ⁻¹` is not in `Ō_v` (`R` nontrivial).
Catalogue: nt-con-the-unramified-maximal-torus-t-attached-to-0-and-its-root-sy. -/
theorem span_inv_unif_smul_rootVector_not_integral [Nontrivial R]
    {γ : lieAlgebra k H (LaurentSeries R)} (Φ : RootDecomposition k H R γ) (α : Φ.Root)
    (p : lieAlgebra k H (LaurentSeries R) × (Φ.Root → LaurentSeries R))
    (hp : toConv γ.1 * toConv p.1.1 = toConv p.1.1 * toConv γ.1 ∧
      (HahnSeries.single (-1 : ℤ) (1 : R) • Φ.rootVector α).1 =
        p.1.1 + ∑ β, p.2 β • (Φ.rootVector β).1) :
    p.2 α ∉ Set.range (HahnSeries.ofPowerSeries ℤ R) := by
  rintro ⟨f, hf⟩
  rw [span_smul_rootVector k H R Φ α _ p hp] at hf
  simp only [Pi.single_eq_same] at hf
  have h := congrArg (fun x : LaurentSeries R => x.coeff (-1)) hf
  simp only [PowerSeries.coeff_coe, HahnSeries.coeff_single_same] at h
  exact one_ne_zero (h.symm.trans (if_pos (by norm_num)))

variable {k H R}

/-- A family listing a root twice is rejected: if `Ψ` indexes `Σ ⊔ Σ` by the characters of `Φ`
(each root of `Φ` repeated), then `Φ` has no roots.
Catalogue: nt-con-the-unramified-maximal-torus-t-attached-to-0-and-its-root-sy. -/
theorem isEmpty_root_of_doubled {γ : lieAlgebra k H (LaurentSeries R)}
    (Φ Ψ : RootDecomposition k H R γ) (e : Ψ.Root ≃ Φ.Root ⊕ Φ.Root)
    (he : ∀ β, Ψ.character β = Φ.character ((e β).elim id id)) : IsEmpty Φ.Root :=
  ⟨fun α => Sum.inl_ne_inr (a := α) (b := α) (e.symm.injective (Ψ.character_injective (by
    rw [he, he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)))⟩

/-- `J(Ō_v)` lands in `I_γ(Ō_v) = I_γ(F̄_v) ∩ G(Ō_v)`.
Catalogue: nt-def-general-smooth-connected-fiber-group-scheme-ja-comparing-to. -/
theorem CentralizerModel.exists_arcCentralizer {γ : lieAlgebra k H (LaurentSeries R)}
    (J : CentralizerModel k H R γ) (j : Points (PowerSeries k) J.A (PowerSeries R)) :
    ∃ a ∈ arcCentralizer k H R γ,
      ArcGroup.toLoopGroup k H R a = J.toCentralizer (J.arcToLoop j) := by
  obtain ⟨a, ha⟩ := J.toCentralizer_arc j
  exact ⟨a, show ArcGroup.toLoopGroup k H R a ∈ loopCentralizer k H R γ by
    rw [ha]; exact (J.toCentralizer _).2, ha⟩

/-- Points of a commutative group scheme commute (`A` cocommutative). -/
theorem points_mul_comm {S A T : Type*} [CommRing S] [CommRing A] [HopfAlgebra S A]
    [Coalgebra.IsCocomm S A] [CommRing T] [Algebra S T] (a b : Points S A T) : a * b = b * a :=
  Units.ext (mul_comm (a : WithConv (A →ₐ[S] T)) b)

/-- No centraliser model exists when `I_γ(F̄_v)` is not commutative (`J` is commutative and
`J(F̄_v) → I_γ(F̄_v)` is onto).
Catalogue: nt-def-general-smooth-connected-fiber-group-scheme-ja-comparing-to. -/
theorem CentralizerModel.isEmpty_of_not_commute {γ : lieAlgebra k H (LaurentSeries R)}
    (g h : loopCentralizer k H R γ) (hgh : g * h ≠ h * g) :
    IsEmpty (CentralizerModel k H R γ) := by
  refine ⟨fun J => hgh ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, J.toCentralizer a = g := J.bijective_toCentralizer.2 g
  obtain ⟨b, rfl⟩ : ∃ b, J.toCentralizer b = h := J.bijective_toCentralizer.2 h
  rw [← map_mul, ← map_mul, points_mul_comm a b]

/-- `P_v(J)` is commutative.
Catalogue: nt-con-symmetry-group-pv-ja-for-the-general-ja-and-its-action-on-mv. -/
theorem CentralizerModel.symmetryGroup_mul_comm {γ : lieAlgebra k H (LaurentSeries R)}
    (J : CentralizerModel k H R γ) (a b : J.SymmetryGroup) : a * b = b * a := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, points_mul_comm a b]

/-- For commutative `G`, `J(Ō_v)` acts trivially on `M_v(γ)` (so the action descends to `P_v(J)`).
Catalogue: nt-con-symmetry-group-pv-ja-for-the-general-ja-and-its-action-on-mv. -/
theorem CentralizerModel.arcToLoop_smul_of_isCocomm [Coalgebra.IsCocomm k H]
    {γ : lieAlgebra k H (LaurentSeries R)} (J : CentralizerModel k H R γ)
    (j : Points (PowerSeries k) J.A (PowerSeries R)) (x : affineSpringerFiber k H R γ) :
    J.arcToLoop j • x = x := by
  obtain ⟨a, ha⟩ := J.toCentralizer_arc j
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x : AffineGrassmannian k H R)
  refine Subtype.ext ?_
  change (J.toCentralizer (J.arcToLoop j) : LoopGroup k H R) • (x : AffineGrassmannian k H R) = x
  change ArcGroup.toLoopGroup k H R a = (J.toCentralizer (J.arcToLoop j) : LoopGroup k H R) at ha
  rw [← ha, ← hg, MulAction.Quotient.smul_mk, smul_eq_mul, points_mul_comm]
  exact QuotientGroup.eq.mpr ⟨a⁻¹, by rw [map_inv, mul_inv_rev, inv_mul_cancel_right]⟩

/-- `J(Ō_v)` dies in `P_v(J)`.
Catalogue: nt-con-symmetry-group-pv-ja-for-the-general-ja-and-its-action-on-mv. -/
theorem CentralizerModel.mk_arcToLoop {γ : lieAlgebra k H (LaurentSeries R)}
    (J : CentralizerModel k H R γ) (j : Points (PowerSeries k) J.A (PowerSeries R)) :
    (QuotientGroup.mk (J.arcToLoop j) : J.SymmetryGroup) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨j, rfl⟩

/-- The stabiliser of `x ∈ M_v(γ)` in `J(F̄_v)` is the preimage of its stabiliser in `G(F̄_v)`.
Catalogue: nt-con-symmetry-group-pv-ja-for-the-general-ja-and-its-action-on-mv. -/
theorem CentralizerModel.mem_stabilizer_iff {γ : lieAlgebra k H (LaurentSeries R)}
    (J : CentralizerModel k H R γ) (x : affineSpringerFiber k H R γ) (j : J.LoopPoints) :
    j ∈ MulAction.stabilizer J.LoopPoints x ↔
      (J.toCentralizer j : LoopGroup k H R) • (x : AffineGrassmannian k H R) = x :=
  MulAction.mem_stabilizer_iff.trans Subtype.ext_iff

end Fibre

section Haar

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {γ : lieAlgebra k H (LaurentSeries k)} {J : CentralizerModel k H k γ}

/-- `0 < vol(J(O_v), dt_v) < ∞`.
Catalogue: nt-con-local-trivializations-and-haar-measures-converting-the-local. -/
theorem LocalHaarDatum.volume_pos_lt_top (D : LocalHaarDatum J) :
    0 < D.volume ∧ D.volume < ⊤ :=
  ⟨D.isOpen_arc.measure_pos D.measure ⟨1, one_mem J.arcToLoop.range⟩,
    D.isCompact_arc.measure_lt_top⟩

/-- Every translate `j·J(O_v)` has volume `vol(J(O_v), dt_v)`.
Catalogue: nt-con-local-trivializations-and-haar-measures-converting-the-local. -/
theorem LocalHaarDatum.measure_smul_arc (D : LocalHaarDatum J) (j : J.LoopPoints) :
    D.measure (j • (J.arcToLoop.range : Set J.LoopPoints)) = D.volume := by
  have := D.isTopologicalGroup
  exact MeasureTheory.measure_smul (μ := D.measure) j _

end Haar

section Components

open CommGroup

/-- `cl(x)` is an isomorphism invariant: `(m, p) ≅ (hm, h p σ(h)⁻¹)` have the same class.
Catalogue: nt-def-group-of-conjugacy-classes-p-in-the-locally-of-finite-type-s. -/
theorem frobeniusClass_eq_of_hom {P M : Type*} [CommGroup P] [MulAction P M] (σ : P →* P)
    (σM : M → M) (x y : {x : M × P // x.2 • σM x.1 = x.1}) (h : P)
    (hy : y.1.2 = h * x.1.2 * (σ h)⁻¹) : frobeniusClass P σ σM y = frobeniusClass P σ σM x := by
  have h1 : (QuotientGroup.mk (h / σ h) : SigmaCoinvariants P σ) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨h, rfl⟩
  have h2 : y.1.2 = x.1.2 * (h / σ h) := by rw [hy, div_eq_mul_inv]; ac_rfl
  show (QuotientGroup.mk y.1.2 : SigmaCoinvariants P σ) = QuotientGroup.mk x.1.2
  rw [h2, QuotientGroup.mk_mul, h1, mul_one]

/-- Trivial Frobenius: `P_σ = P`.
Catalogue: nt-def-group-of-conjugacy-classes-p-in-the-locally-of-finite-type-s. -/
theorem card_sigmaCoinvariants_id (P : Type*) [CommGroup P] :
    Nat.card (SigmaCoinvariants P (MonoidHom.id P)) = Nat.card P := by
  have h : (MonoidHom.id P / MonoidHom.id P).range = ⊥ := by rw [div_self', MonoidHom.range_one]
  exact Nat.card_congr
    ((QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot).toEquiv

end Components

section Degenerate

/-- Degenerate root decomposition: the trivial group `G = Spec ℚ`, `γ = 0`, `Σ = ∅`.
Catalogue: nt-con-the-unramified-maximal-torus-t-attached-to-0-and-its-root-sy. -/
def rootDecomposition_trivial : RootDecomposition.{0} ℚ ℚ ℚ 0 where
  Root := PEmpty
  character α := α.elim
  rootVector α := α.elim
  rootVector_ne_zero α := α.elim
  character_injective α := α.elim
  adjoint_rootVector α := α.elim
  eigenvalue α := α.elim
  eigenvalue_ne_zero α := α.elim
  bracket_rootVector α := α.elim
  span X := ⟨(X, fun α => α.elim),
    ⟨by simp only [ZeroMemClass.coe_zero, toConv_zero, zero_mul, mul_zero],
      by simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]⟩,
    fun p hp => Prod.ext (Subtype.ext (by
      rw [hp.2, Finset.univ_eq_empty, Finset.sum_empty, add_zero])) (funext fun α => α.elim)⟩

universe u

/-- The trivial group `Spec K` has one point. -/
theorem subsingleton_points_self (K S : Type*) [CommRing K] [CommRing S] [Algebra K S] :
    Subsingleton (Points K K S) :=
  ⟨fun _ _ => Units.ext (ofConv_injective (Subsingleton.elim _ _))⟩

/-- The trivial group `G = Spec k` has the centraliser model `J = Spec k[[ϖ]]` at `γ = 0`. -/
def centralizerModel_trivial (k : Type u) [Field k] (R : Type*) [CommRing R] [Algebra k R] :
    CentralizerModel.{u} k k R 0 :=
  { A := PowerSeries k
    smooth := {}
    connected_special := by
      rw [Algebra.algebraMap_self, Ideal.map_id]
      have : (Ideal.span {(PowerSeries.X : PowerSeries k)}).IsPrime :=
        (Ideal.span_singleton_prime PowerSeries.X_ne_zero).mpr PowerSeries.X_prime
      infer_instance
    connected_generic := by
      have : IsDomain (Localization.Away
          ((algebraMap (PowerSeries k) (PowerSeries k)) PowerSeries.X)) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
          (by rw [Algebra.algebraMap_self, RingHom.id_apply]; exact PowerSeries.X_ne_zero))
      infer_instance
    hom := (Bialgebra.TensorProduct.rid k (PowerSeries k) (PowerSeries k) :
      PowerSeries k ⊗[k] k →ₐc[PowerSeries k] PowerSeries k)
    mem_loopCentralizer := fun j => by
      have := subsingleton_points_self k (LaurentSeries R)
      rw [Subsingleton.elim (loopPointsMap k k R _ j) 1]
      exact one_mem _
    bijective_toCentralizer := by
      have := subsingleton_points_self k (LaurentSeries R)
      have := subsingleton_points_self (PowerSeries k) (LaurentSeries R)
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
    toCentralizer_arc := fun _ => by
      have := subsingleton_points_self k (LaurentSeries R)
      exact ⟨1, Subsingleton.elim _ _⟩ }

/-- Centraliser models exist: the trivial group at `γ = 0` has one.
Catalogue: nt-def-general-smooth-connected-fiber-group-scheme-ja-comparing-to. -/
theorem nonempty_centralizerModel_trivial (k : Type u) [Field k] (R : Type*) [CommRing R]
    [Algebra k R] : Nonempty (CentralizerModel.{u} k k R 0) :=
  ⟨centralizerModel_trivial k R⟩

end Degenerate

end AffineSpringerSanity

namespace Given_73656eb0

namespace GivenExample

def target : Prop :=
    ∃ (k : Type)
      (inst1 : CommRing.{0} k)
      (H : Type)
      (inst3 : CommRing.{0} H)
      (inst4 : HopfAlgebra.{0, 0} k H)
      (R : Type)
      (inst6 : CommRing.{0} R)
      (inst7 : Algebra.{0, 0} k R)
      (γ : Subtype.{1} fun (x : HopfAlgebra.LinearForms.{0, 0, 0} k H (LaurentSeries.{0} R)) => Membership.mem.{0, 0} (HopfAlgebra.lieAlgebra.{0, 0, 0} k H (LaurentSeries.{0} R)) x)
      (s : AlgebraicGeometry.RootDecomposition.{0, 0, 0, 0} k H R γ),
      Nontrivial.{0} k ∧
      Nontrivial.{0} H ∧
      Nontrivial.{0} R ∧
      Nontrivial.{0} (AlgebraicGeometry.RootDecomposition.Root.{0, 0, 0, 0} s)

end GivenExample

namespace Sol

open WithConv TensorProduct

section general
variable {k H K : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing K] [Algebra k K]

theorem KL_aux (f h f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ : H →ₗ[k] K)
    (hf : ∀ x y, f (x * y) = f₁ x * f₂ y + f₃ x * f₄ y)
    (hh : ∀ x y, h (x * y) = h₁ x * h₂ y + h₃ x * h₄ y) (u v : H ⊗[k] H) :
    LinearMap.mul' k K (TensorProduct.map f h (u * v)) =
      LinearMap.mul' k K (TensorProduct.map f₁ h₁ u) *
          LinearMap.mul' k K (TensorProduct.map f₂ h₂ v) +
        LinearMap.mul' k K (TensorProduct.map f₁ h₃ u) *
          LinearMap.mul' k K (TensorProduct.map f₂ h₄ v) +
        LinearMap.mul' k K (TensorProduct.map f₃ h₁ u) *
          LinearMap.mul' k K (TensorProduct.map f₄ h₂ v) +
        LinearMap.mul' k K (TensorProduct.map f₃ h₃ u) *
          LinearMap.mul' k K (TensorProduct.map f₄ h₄ v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x₁ x₂ =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul y₁ y₂ => simp [hf, hh]; ring
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring

/-- If `F (x * y) = F₁ x * F₂ y + F₃ x * F₄ y` and `G (x * y) = G₁ x * G₂ y + G₃ x * G₄ y`, then
the convolution product `F * G` satisfies the product rule obtained by multiplying these out. -/
theorem KL (F F₁ F₂ F₃ F₄ G G₁ G₂ G₃ G₄ : WithConv (H →ₗ[k] K))
    (hF : ∀ x y, F (x * y) = F₁ x * F₂ y + F₃ x * F₄ y)
    (hG : ∀ x y, G (x * y) = G₁ x * G₂ y + G₃ x * G₄ y) (x y : H) :
    (F * G) (x * y) = (F₁ * G₁) x * (F₂ * G₂) y + (F₁ * G₃) x * (F₂ * G₄) y +
      (F₃ * G₁) x * (F₄ * G₂) y + (F₃ * G₃) x * (F₄ * G₄) y := by
  simp only [LinearMap.convMul_apply, Bialgebra.comul_mul]
  exact KL_aux _ _ _ _ _ _ _ _ _ _ hF hG _ _

end general

end Sol

namespace Sol

open MvPolynomial TensorProduct

noncomputable section HHdef
variable (k : Type*) [CommRing k]

/-- The defining relation `a * a' = 1`. -/
def rel : MvPolynomial (Fin 4) k := X 0 * X 1 - 1

/-- The coordinate ring of `G_a² ⋊ G_m` (weights `1` and `-1`). -/
def HH : Type _ := MvPolynomial (Fin 4) k ⧸ Ideal.span {rel k}

instance instCommRingHH : CommRing (HH k) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 4) k ⧸ Ideal.span {rel k}))

instance instAlgebraHH : Algebra k (HH k) :=
  inferInstanceAs (Algebra k (MvPolynomial (Fin 4) k ⧸ Ideal.span {rel k}))

/-- The quotient map. -/
def mkHH : MvPolynomial (Fin 4) k →ₐ[k] HH k := Ideal.Quotient.mkₐ k (Ideal.span {rel k})

theorem mkHH_surjective : Function.Surjective (mkHH k) :=
  Ideal.Quotient.mkₐ_surjective k (Ideal.span {rel k})

/-- The generators `a, a', b, c`. -/
def gen (i : Fin 4) : HH k := mkHH k (X i)

theorem mkHH_rel : mkHH k (rel k) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem gen_mul : gen k 0 * gen k 1 = 1 := by
  have h2 : mkHH k (rel k) = gen k 0 * gen k 1 - 1 := by
    simp only [rel, gen, map_sub, map_mul, map_one]
  rw [mkHH_rel] at h2
  exact (sub_eq_zero.mp h2.symm)

theorem gen_mul' : gen k 1 * gen k 0 = 1 := by rw [mul_comm, gen_mul]

variable {k}

theorem lift_aux {A : Type*} [CommRing A] [Algebra k A] (v : Fin 4 → A) (h : v 0 * v 1 = 1) :
    ∀ p : MvPolynomial (Fin 4) k, p ∈ Ideal.span {rel k} → aeval v p = 0 := by
  intro p hp
  have hle : Ideal.span {rel k} ≤ RingHom.ker (aeval v : MvPolynomial (Fin 4) k →ₐ[k] A) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simp [rel, h]
  exact RingHom.mem_ker.mp (hle hp)

/-- The universal property of `HH k`: an algebra map out of `HH k` is given by the images
`v 0, v 1, v 2, v 3` of the generators, subject to `v 0 * v 1 = 1`. -/
def lift {A : Type*} [CommRing A] [Algebra k A] (v : Fin 4 → A) (h : v 0 * v 1 = 1) :
    HH k →ₐ[k] A :=
  Ideal.Quotient.liftₐ (Ideal.span {rel k}) (aeval v) (lift_aux v h)

@[simp]
theorem lift_gen {A : Type*} [CommRing A] [Algebra k A] (v : Fin 4 → A) (h : v 0 * v 1 = 1)
    (i : Fin 4) : lift v h (gen k i) = v i := by
  have : lift v h (gen k i) = aeval v (X i : MvPolynomial (Fin 4) k) := rfl
  rw [this, aeval_X]

/-- Induction on the elements of `HH k`. -/
theorem HH_induction (P : HH k → Prop) (hC : ∀ r : k, P (algebraMap k (HH k) r))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ x i, P x → P (x * gen k i)) :
    ∀ x, P x := by
  intro x
  obtain ⟨p, rfl⟩ := mkHH_surjective k x
  induction p using MvPolynomial.induction_on with
  | C r =>
    have : mkHH k (C r) = algebraMap k (HH k) r := (mkHH k).commutes r
    rw [this]; exact hC r
  | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
  | mul_X p i hp => rw [map_mul]; exact hmul _ i hp

/-- Algebra maps out of `HH k` are determined by their values on the generators. -/
theorem HH_algHom_ext {A : Type*} [Semiring A] [Algebra k A] (f g : HH k →ₐ[k] A)
    (h : ∀ i, f (gen k i) = g (gen k i)) : f = g := by
  apply AlgHom.ext
  intro x
  induction x using HH_induction with
  | hC r => rw [AlgHom.commutes, AlgHom.commutes]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hmul x i hx => rw [map_mul, map_mul, hx, h i]

end HHdef

end Sol

namespace Sol

open MvPolynomial TensorProduct

noncomputable section HHbialg
variable (k : Type*) [CommRing k]

/-- Values of the comultiplication on the generators. -/
def comulV : Fin 4 → HH k ⊗[k] HH k :=
  ![gen k 0 ⊗ₜ gen k 0, gen k 1 ⊗ₜ gen k 1,
    gen k 2 ⊗ₜ 1 + gen k 0 ⊗ₜ gen k 2, gen k 3 ⊗ₜ 1 + gen k 1 ⊗ₜ gen k 3]

theorem comulV_mul : comulV k 0 * comulV k 1 = 1 := by
  simp [comulV, gen_mul, Algebra.TensorProduct.one_def]

/-- The comultiplication. -/
def comulHom : HH k →ₐ[k] HH k ⊗[k] HH k := lift (comulV k) (comulV_mul k)

/-- The counit. -/
def counitHom : HH k →ₐ[k] k := lift ![1, 1, 0, 0] (by simp)

/-- Values of the antipode on the generators. -/
def antipodeV : Fin 4 → HH k :=
  ![gen k 1, gen k 0, -(gen k 1 * gen k 2), -(gen k 0 * gen k 3)]

theorem antipodeV_mul : antipodeV k 0 * antipodeV k 1 = 1 := gen_mul' k

/-- The antipode. -/
def antipodeHom : HH k →ₐ[k] HH k := lift (antipodeV k) (antipodeV_mul k)

theorem comulHom_coassoc :
    (Algebra.TensorProduct.assoc k k k (HH k) (HH k) (HH k)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulHom k) (.id k (HH k))).comp (comulHom k))
      = (Algebra.TensorProduct.map (.id k (HH k)) (comulHom k)).comp (comulHom k) := by
  apply HH_algHom_ext
  intro i
  fin_cases i <;>
    simp [comulHom, comulV, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.one_def, add_assoc]

theorem comulHom_rTensor :
    (Algebra.TensorProduct.map (counitHom k) (.id k (HH k))).comp (comulHom k)
      = (Algebra.TensorProduct.lid k (HH k)).symm := by
  apply HH_algHom_ext
  intro i
  fin_cases i <;>
    simp [comulHom, comulV, counitHom]

theorem comulHom_lTensor :
    (Algebra.TensorProduct.map (.id k (HH k)) (counitHom k)).comp (comulHom k)
      = (Algebra.TensorProduct.rid k k (HH k)).symm := by
  apply HH_algHom_ext
  intro i
  fin_cases i <;>
    simp [comulHom, comulV, counitHom]

end HHbialg

end Sol

namespace Sol

open MvPolynomial TensorProduct

noncomputable section HHhopf
variable (k : Type*) [CommRing k]

instance instBialgebraHH : Bialgebra k (HH k) :=
  Bialgebra.ofAlgHom (comulHom k) (counitHom k) (comulHom_coassoc k) (comulHom_rTensor k)
    (comulHom_lTensor k)

theorem comul_eq (x : HH k) : Coalgebra.comul (R := k) x = comulHom k x := rfl

theorem counit_eq (x : HH k) : Coalgebra.counit (R := k) x = counitHom k x := rfl

@[simp] theorem comul_gen0 : Coalgebra.comul (R := k) (gen k 0) = gen k 0 ⊗ₜ gen k 0 := by
  simp [comul_eq, comulHom, comulV]

@[simp] theorem comul_gen1 : Coalgebra.comul (R := k) (gen k 1) = gen k 1 ⊗ₜ gen k 1 := by
  simp [comul_eq, comulHom, comulV]

@[simp] theorem comul_gen2 :
    Coalgebra.comul (R := k) (gen k 2) = gen k 2 ⊗ₜ 1 + gen k 0 ⊗ₜ gen k 2 := by
  simp [comul_eq, comulHom, comulV]

@[simp] theorem comul_gen3 :
    Coalgebra.comul (R := k) (gen k 3) = gen k 3 ⊗ₜ 1 + gen k 1 ⊗ₜ gen k 3 := by
  simp [comul_eq, comulHom, comulV]

@[simp] theorem counit_gen0 : Coalgebra.counit (R := k) (gen k 0) = 1 := by
  simp [counit_eq, counitHom]

@[simp] theorem counit_gen1 : Coalgebra.counit (R := k) (gen k 1) = 1 := by
  simp [counit_eq, counitHom]

@[simp] theorem counit_gen2 : Coalgebra.counit (R := k) (gen k 2) = 0 := by
  simp [counit_eq, counitHom]

@[simp] theorem counit_gen3 : Coalgebra.counit (R := k) (gen k 3) = 0 := by
  simp [counit_eq, counitHom]

theorem antipode_left :
    (Algebra.TensorProduct.lift (antipodeHom k) (.id k (HH k)) fun _ ↦ Commute.all _).comp
        (Bialgebra.comulAlgHom k (HH k)) =
      (Algebra.ofId k (HH k)).comp (Bialgebra.counitAlgHom k (HH k)) := by
  apply HH_algHom_ext
  intro i
  fin_cases i <;> simp [antipodeHom, antipodeV, gen_mul, gen_mul']

theorem antipode_right :
    (Algebra.TensorProduct.lift (.id k (HH k)) (antipodeHom k) fun _ _ ↦ Commute.all _ _).comp
        (Bialgebra.comulAlgHom k (HH k)) =
      (Algebra.ofId k (HH k)).comp (Bialgebra.counitAlgHom k (HH k)) := by
  apply HH_algHom_ext
  intro i
  fin_cases i
  · simp [antipodeHom, antipodeV, gen_mul]
  · simp [antipodeHom, antipodeV, gen_mul']
  · simp [antipodeHom, antipodeV, ← mul_assoc, gen_mul]
  · simp [antipodeHom, antipodeV, ← mul_assoc, gen_mul']

instance instHopfAlgebraHH : HopfAlgebra k (HH k) :=
  HopfAlgebra.ofAlgHom (antipodeHom k) (antipode_left k) (antipode_right k)

end HHhopf

end Sol

namespace Sol

open WithConv TensorProduct

noncomputable section Lie
variable {k : Type*} [CommRing k] {K : Type*} [CommRing K] [Algebra k K]

/-- `g`-derivations `HH k → K`, for a point `g : HH k →ₐ[k] K`. -/
def IsDer (g : HH k →ₐ[k] K) (D : HH k →ₗ[k] K) : Prop :=
  ∀ x y, D (x * y) = g x * D y + g y * D x

theorem IsDer.apply_one {g : HH k →ₐ[k] K} {D : HH k →ₗ[k] K} (h : IsDer g D) : D 1 = 0 := by
  have h1 := h 1 1
  simp only [mul_one, _root_.map_one, one_mul] at h1
  linear_combination -h1

theorem IsDer.sub {g : HH k →ₐ[k] K} {D₁ D₂ : HH k →ₗ[k] K} (h₁ : IsDer g D₁)
    (h₂ : IsDer g D₂) : IsDer g (D₁ - D₂) := by
  intro x y
  simp only [LinearMap.sub_apply, h₁ x y, h₂ x y]
  ring

/-- A `g`-derivation vanishing on the generators `a, b, c` is zero. -/
theorem IsDer.eq_zero {g : HH k →ₐ[k] K} {D : HH k →ₗ[k] K} (h : IsDer g D)
    (h0 : D (gen k 0) = 0) (h2 : D (gen k 2) = 0) (h3 : D (gen k 3) = 0) : D = 0 := by
  have h1 : D (gen k 1) = 0 := by
    have e := h (gen k 0) (gen k 1)
    rw [gen_mul, h.apply_one, h0, mul_zero, add_zero] at e
    have e2 : g (gen k 1) * g (gen k 0) = 1 := by
      rw [← _root_.map_mul, gen_mul', _root_.map_one]
    calc D (gen k 1) = (g (gen k 1) * g (gen k 0)) * D (gen k 1) := by rw [e2, one_mul]
      _ = g (gen k 1) * (g (gen k 0) * D (gen k 1)) := by ring
      _ = 0 := by rw [← e, mul_zero]
  have hgen : ∀ i, D (gen k i) = 0 := by
    intro i; fin_cases i <;> assumption
  apply LinearMap.ext
  intro x
  induction x using HH_induction with
  | hC r => rw [Algebra.algebraMap_eq_smul_one, _root_.map_smul, h.apply_one, smul_zero]; rfl
  | hadd x y hx hy => rw [_root_.map_add, hx, hy]; simp
  | hmul x i hx => rw [h, hgen i, hx]; simp

/-- Two `g`-derivations agreeing on the generators `a, b, c` are equal. -/
theorem der_ext (g : HH k →ₐ[k] K) {D₁ D₂ : HH k →ₗ[k] K} (h₁ : IsDer g D₁) (h₂ : IsDer g D₂)
    (h0 : D₁ (gen k 0) = D₂ (gen k 0)) (h2 : D₁ (gen k 2) = D₂ (gen k 2))
    (h3 : D₁ (gen k 3) = D₂ (gen k 3)) : D₁ = D₂ := by
  have := (h₁.sub h₂).eq_zero (by simp [h0]) (by simp [h2]) (by simp [h3])
  exact sub_eq_zero.mp this

variable (k K) in
/-- The identity point of `G(K)`, as an algebra map. -/
def epsK : HH k →ₐ[k] K := (Algebra.ofId k K).comp (Bialgebra.counitAlgHom k (HH k))

theorem epsK_apply (x : HH k) : epsK k K x = algebraMap k K (Coalgebra.counit x) := rfl

/-- The Lie algebra of the scaffolding consists of the derivations at the identity point. -/
theorem mem_lieAlgebra_iff (X : HH k →ₗ[k] K) :
    X ∈ HopfAlgebra.lieAlgebra k (HH k) K ↔ IsDer (epsK k K) X := Iff.rfl

/-- The point `(a, b, c) = (1 + x ε, y ε, z ε)` of `G(K[[ε]])`: its first order part is the
tangent vector with coordinates `(x, y, z)`. -/
def dualV (x y z : K) : Fin 4 → PowerSeries K :=
  ![1 + PowerSeries.C x * PowerSeries.X,
    PowerSeries.invOfUnit (1 + PowerSeries.C x * PowerSeries.X) 1,
    PowerSeries.C y * PowerSeries.X, PowerSeries.C z * PowerSeries.X]

theorem dualV_mul (x y z : K) : dualV x y z 0 * dualV x y z 1 = 1 := by
  simp [dualV]

variable (k) in
/-- The algebra map `HH k → K[[ε]]` given by `dualV`. -/
def dualHom (x y z : K) : HH k →ₐ[k] PowerSeries K := lift (dualV x y z) (dualV_mul x y z)

theorem dualHom_constantCoeff (x y z : K) (h : HH k) :
    PowerSeries.constantCoeff (dualHom k x y z h) = epsK k K h := by
  induction h using HH_induction with
  | hC r => simp [PowerSeries.algebraMap_apply]
  | hadd p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | hmul p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i <;> simp [dualHom, dualV, epsK_apply]

variable (k) in
/-- The tangent vector `x A + y B + z C` at the identity with coordinates `(x, y, z)`. -/
def derOf (x y z : K) : HH k →ₗ[k] K where
  toFun h := PowerSeries.coeff 1 (dualHom k x y z h)
  map_add' := by intros; simp
  map_smul' := by intros; simp

theorem derOf_apply (x y z : K) (h : HH k) :
    derOf k x y z h = PowerSeries.coeff 1 (dualHom k x y z h) := rfl

@[simp] theorem derOf_gen0 (x y z : K) : derOf k x y z (gen k 0) = x := by
  simp [derOf_apply, dualHom, dualV]

@[simp] theorem derOf_gen2 (x y z : K) : derOf k x y z (gen k 2) = y := by
  simp [derOf_apply, dualHom, dualV]

@[simp] theorem derOf_gen3 (x y z : K) : derOf k x y z (gen k 3) = z := by
  simp [derOf_apply, dualHom, dualV]

theorem derOf_isDer (x y z : K) : IsDer (epsK k K) (derOf k x y z) := by
  intro p q
  simp only [derOf_apply, map_mul, PowerSeries.coeff_one_mul, dualHom_constantCoeff]
  ring

theorem derOf_mem (x y z : K) : derOf k x y z ∈ HopfAlgebra.lieAlgebra k (HH k) K :=
  derOf_isDer x y z

end Lie

end Sol

namespace Sol

open WithConv TensorProduct

noncomputable section Conv
variable {k : Type*} [CommRing k] {K : Type*} [CommRing K] [Algebra k K]

theorem IsDer.apply_gen1 {D : HH k →ₗ[k] K} (h : IsDer (epsK k K) D) :
    D (gen k 1) = -D (gen k 0) := by
  have e := h (gen k 0) (gen k 1)
  rw [gen_mul, h.apply_one] at e
  simp only [epsK_apply, counit_gen0, counit_gen1, map_one, one_mul] at e
  linear_combination -e

/-- For a point `g` and a tangent vector `D` at the identity, `g * D` is a `g`-derivation. -/
theorem conv_isDer_left (g : HH k →ₐ[k] K) {D : HH k →ₗ[k] K} (hD : IsDer (epsK k K) D) :
    IsDer g (toConv g.toLinearMap * toConv D).ofConv := by
  intro x y
  have := KL (toConv g.toLinearMap) (toConv g.toLinearMap) (toConv g.toLinearMap) 0 0
    (toConv D) 1 (toConv D) (toConv D) 1
    (fun x y => by simp) (fun x y => by simp [hD x y, epsK_apply]; ring) x y
  simp only [mul_one, zero_mul] at this
  rw [this]
  simp
  ring

/-- For a point `g` and a tangent vector `D` at the identity, `D * g` is a `g`-derivation. -/
theorem conv_isDer_right (g : HH k →ₐ[k] K) {D : HH k →ₗ[k] K} (hD : IsDer (epsK k K) D) :
    IsDer g (toConv D * toConv g.toLinearMap).ofConv := by
  intro x y
  have := KL (toConv D) 1 (toConv D) (toConv D) 1
    (toConv g.toLinearMap) (toConv g.toLinearMap) (toConv g.toLinearMap) 0 0
    (fun x y => by simp [hD x y, epsK_apply]; ring) (fun x y => by simp) x y
  simp only [one_mul, mul_zero] at this
  rw [this]
  simp
  ring

theorem conv_mul_apply_mul {D₁ D₂ : HH k →ₗ[k] K} (h₁ : IsDer (epsK k K) D₁)
    (h₂ : IsDer (epsK k K) D₂) (x y : HH k) :
    (toConv D₁ * toConv D₂) (x * y) = epsK k K x * (toConv D₁ * toConv D₂) y + D₂ x * D₁ y
      + D₁ x * D₂ y + (toConv D₁ * toConv D₂) x * epsK k K y := by
  have := KL (toConv D₁) 1 (toConv D₁) (toConv D₁) 1 (toConv D₂) 1 (toConv D₂) (toConv D₂) 1
    (fun x y => by simp [h₁ x y, epsK_apply]; ring)
    (fun x y => by simp [h₂ x y, epsK_apply]; ring) x y
  simp only [one_mul, mul_one] at this
  rw [this]
  simp [epsK_apply]

/-- The commutator of two tangent vectors at the identity is a tangent vector at the identity. -/
theorem bracket_isDer {D₁ D₂ : HH k →ₗ[k] K} (h₁ : IsDer (epsK k K) D₁)
    (h₂ : IsDer (epsK k K) D₂) :
    IsDer (epsK k K) (toConv D₁ * toConv D₂ - toConv D₂ * toConv D₁).ofConv := by
  intro x y
  have e1 := conv_mul_apply_mul h₁ h₂ x y
  have e2 := conv_mul_apply_mul h₂ h₁ x y
  simp only [ofConv_sub, LinearMap.sub_apply]
  rw [e1, e2]
  ring

end Conv

end Sol

namespace Sol

open WithConv TensorProduct

noncomputable section Formulas
variable {k : Type*} [CommRing k] {K : Type*} [CommRing K] [Algebra k K]

@[simp] theorem derOf_one (x y z : K) : derOf k x y z (1 : HH k) = 0 :=
  (derOf_isDer x y z).apply_one

@[simp] theorem derOf_gen1 (x y z : K) : derOf k x y z (gen k 1) = -x := by
  rw [(derOf_isDer x y z).apply_gen1, derOf_gen0]

theorem lie_ext {X Y : HH k →ₗ[k] K} (hX : X ∈ HopfAlgebra.lieAlgebra k (HH k) K)
    (hY : Y ∈ HopfAlgebra.lieAlgebra k (HH k) K)
    (h0 : X (gen k 0) = Y (gen k 0)) (h2 : X (gen k 2) = Y (gen k 2))
    (h3 : X (gen k 3) = Y (gen k 3)) : X = Y :=
  der_ext (epsK k K) hX hY h0 h2 h3

/-- Every element of the Lie algebra is `x A + y B + z C`. -/
theorem eq_derOf {X : HH k →ₗ[k] K} (hX : X ∈ HopfAlgebra.lieAlgebra k (HH k) K) :
    X = derOf k (X (gen k 0)) (X (gen k 2)) (X (gen k 3)) :=
  lie_ext hX (derOf_mem _ _ _) (by simp) (by simp) (by simp)

theorem derOf_smul (c x y z : K) : c • derOf k x y z = derOf k (c * x) (c * y) (c * z) :=
  lie_ext (Submodule.smul_mem _ c (derOf_mem x y z)) (derOf_mem _ _ _)
    (by simp) (by simp) (by simp)

theorem derOf_add (x y z x' y' z' : K) :
    derOf k x y z + derOf k x' y' z' = derOf k (x + x') (y + y') (z + z') :=
  lie_ext (Submodule.add_mem _ (derOf_mem x y z) (derOf_mem x' y' z')) (derOf_mem _ _ _)
    (by simp) (by simp) (by simp)

theorem derOf_zero : derOf k (0 : K) 0 0 = 0 :=
  lie_ext (derOf_mem _ _ _) (Submodule.zero_mem _) (by simp) (by simp) (by simp)

theorem derOf_inj {x y z x' y' z' : K} (h : derOf k x y z = derOf k x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  have h0 := DFunLike.congr_fun h (gen k 0)
  have h2 := DFunLike.congr_fun h (gen k 2)
  have h3 := DFunLike.congr_fun h (gen k 3)
  simp only [derOf_gen0, derOf_gen2, derOf_gen3] at h0 h2 h3
  exact ⟨h0, h2, h3⟩

theorem derOf_ne_zero2 [Nontrivial K] (x z : K) : derOf k x 1 z ≠ 0 := by
  intro h
  have h2 := DFunLike.congr_fun h (gen k 2)
  simp at h2

theorem derOf_ne_zero3 [Nontrivial K] (x y : K) : derOf k x y 1 ≠ 0 := by
  intro h
  have h3 := DFunLike.congr_fun h (gen k 3)
  simp at h3

/-- The adjoint action, in the form `g * X = Ad(g) X * g`. -/
theorem conv_derOf (g : HH k →ₐ[k] K) (x y z : K) :
    toConv g.toLinearMap * toConv (derOf k x y z) =
      toConv (derOf k x (g (gen k 0) * y - x * g (gen k 2))
        (g (gen k 1) * z + x * g (gen k 3))) * toConv g.toLinearMap := by
  apply WithConv.ext
  apply der_ext g (conv_isDer_left g (derOf_isDer x y z))
    (conv_isDer_right g (derOf_isDer _ _ _))
  · simp [mul_comm]
  · simp
  · simp

/-- The Lie bracket: `[A, B] = B`, `[A, C] = -C`, `[B, C] = 0`. -/
theorem bracket_derOf (x y z x' y' z' : K) :
    toConv (derOf k x y z) * toConv (derOf k x' y' z') -
        toConv (derOf k x' y' z') * toConv (derOf k x y z) =
      toConv (derOf k 0 (x * y' - x' * y) (x' * z - x * z')) := by
  apply WithConv.ext
  apply der_ext (epsK k K) (bracket_isDer (derOf_isDer x y z) (derOf_isDer x' y' z'))
    (derOf_isDer _ _ _)
  · simp [mul_comm]
  · simp
  · simp
    ring

/-- The centraliser of `A` in the Lie algebra is `K A`. -/
theorem commute_iff (x y z : K) :
    toConv (derOf k (1 : K) 0 0) * toConv (derOf k x y z) =
      toConv (derOf k x y z) * toConv (derOf k 1 0 0) ↔ y = 0 ∧ z = 0 := by
  rw [← sub_eq_zero, bracket_derOf]
  constructor
  · intro h
    have h' : derOf k 0 (1 * y - x * 0) (x * 0 - 1 * z) = derOf k (0 : K) 0 0 := by
      rw [derOf_zero]; exact toConv_eq_zero.mp h
    obtain ⟨-, h2, h3⟩ := derOf_inj h'
    simp only [one_mul, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h2 h3
    exact ⟨h2, h3⟩
  · rintro ⟨rfl, rfl⟩
    simp [derOf_zero]

end Formulas

end Sol

namespace Sol

open WithConv TensorProduct HopfAlgebra AlgebraicGeometry

noncomputable section Final
variable (k : Type) [CommRing k] (R : Type) [CommRing R] [Algebra k R]

/-- The regular semisimple element `γ = A`. -/
def gam : lieAlgebra k (HH k) (LaurentSeries R) := ⟨derOf k 1 0 0, derOf_mem _ _ _⟩

/-- Evaluation at a group-like element, as a monoid hom on the convolution monoid of points. -/
def evalGL {K : Type*} [CommRing K] [Algebra k K] (a : HH k)
    (ha : Coalgebra.comul (R := k) a = a ⊗ₜ[k] a)
    (ha' : Coalgebra.counit (R := k) a = 1) : WithConv (HH k →ₐ[k] K) →* K where
  toFun f := f.ofConv a
  map_one' := by
    show (1 : WithConv (HH k →ₐ[k] K)) a = 1
    rw [AlgHom.convOne_apply, ha', map_one]
  map_mul' f g := by
    show (f * g) a = f.ofConv a * g.ofConv a
    rw [AlgHom.convMul_apply, ha, Algebra.TensorProduct.lift_tmul]

/-- The character `g ↦ a(g)` of the loop group. -/
def chi0 : LoopGroup k (HH k) R →* (LaurentSeries R)ˣ :=
  Units.map (evalGL k (gen k 0) (comul_gen0 k) (counit_gen0 k))

/-- The character `g ↦ a'(g) = a(g)⁻¹` of the loop group. -/
def chi1 : LoopGroup k (HH k) R →* (LaurentSeries R)ˣ :=
  Units.map (evalGL k (gen k 1) (comul_gen1 k) (counit_gen1 k))

theorem chi0_val (g : LoopGroup k (HH k) R) :
    ((chi0 k R g : (LaurentSeries R)ˣ) : LaurentSeries R) = g.val.ofConv (gen k 0) := rfl

theorem chi1_val (g : LoopGroup k (HH k) R) :
    ((chi1 k R g : (LaurentSeries R)ˣ) : LaurentSeries R) = g.val.ofConv (gen k 1) := rfl

/-- The adjoint action of the loop group on the Lie algebra. -/
theorem smul_derOf (g : LoopGroup k (HH k) R) (x y z : LaurentSeries R) :
    g • toConv (derOf k x y z) =
      toConv (derOf k x (g.val.ofConv (gen k 0) * y - x * g.val.ofConv (gen k 2))
        (g.val.ofConv (gen k 1) * z + x * g.val.ofConv (gen k 3))) := by
  have h1 : ∀ g : LoopGroup k (HH k) R,
      Points.toConvLinear k (HH k) (LaurentSeries R) g = toConv (g.val.ofConv.toLinearMap) :=
    fun _ => rfl
  show Points.toConvLinear k (HH k) (LaurentSeries R) g * toConv (derOf k x y z) *
    Points.toConvLinear k (HH k) (LaurentSeries R) g⁻¹ = _
  rw [h1 g, conv_derOf, mul_assoc, ← h1 g, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- Points with `b = c = 0` centralise `γ`. -/
theorem mem_centralizer (g : LoopGroup k (HH k) R) (h2 : g.val.ofConv (gen k 2) = 0)
    (h3 : g.val.ofConv (gen k 3) = 0) : g ∈ loopCentralizer k (HH k) R (gam k R) := by
  show g • toConv (derOf k 1 0 0) = toConv (derOf k 1 0 0)
  rw [smul_derOf, h2, h3]
  simp

/-- Coordinates of a point of the torus. -/
def torusV {K : Type*} [CommRing K] (u v : K) : Fin 4 → K := ![u, v, 0, 0]

/-- The point `(a, b, c) = (u, 0, 0)` of the torus, where `v = u⁻¹`. -/
def torusPt {K : Type*} [CommRing K] [Algebra k K] (u v : K) (h : u * v = 1) : HH k →ₐ[k] K :=
  lift (torusV u v) h

theorem torusPt_gen {K : Type*} [CommRing K] [Algebra k K] (u v : K) (h : u * v = 1)
    (i : Fin 4) : torusPt k u v h (gen k i) = torusV u v i :=
  lift_gen _ _ _

theorem torusPt_mul {K : Type*} [CommRing K] [Algebra k K] (u v : K) (h : u * v = 1)
    (h' : v * u = 1) :
    (toConv (torusPt k u v h) : WithConv (HH k →ₐ[k] K)) * toConv (torusPt k v u h') = 1 := by
  apply WithConv.ext
  apply HH_algHom_ext
  intro i
  have e : ∀ x : HH k, ((toConv (torusPt k u v h) : WithConv (HH k →ₐ[k] K)) *
      toConv (torusPt k v u h')).ofConv x = Algebra.TensorProduct.lift (torusPt k u v h)
        (torusPt k v u h') (fun _ _ ↦ .all ..) (Coalgebra.comul x) :=
    fun x => AlgHom.convMul_apply _ _ x
  have e1 : ∀ x : HH k, (1 : WithConv (HH k →ₐ[k] K)).ofConv x =
      algebraMap k K (Coalgebra.counit x) := fun x => rfl
  rw [e, e1]
  fin_cases i <;> simp [torusPt_gen, torusV, h, h']

theorem single_mul_single_inv :
    (HahnSeries.single 1 1 : LaurentSeries R) * HahnSeries.single (-1) 1 = 1 := by
  simp

theorem single_inv_mul_single :
    (HahnSeries.single (-1) 1 : LaurentSeries R) * HahnSeries.single 1 1 = 1 := by
  simp

/-- The point `(a, b, c) = (t, 0, 0)` of the loop group. -/
def t0 : LoopGroup k (HH k) R :=
  ⟨toConv (torusPt k _ _ (single_mul_single_inv R)),
    toConv (torusPt k _ _ (single_inv_mul_single R)),
    torusPt_mul k _ _ _ _, torusPt_mul k _ _ _ _⟩

theorem t0_apply (i : Fin 4) : (t0 k R).val.ofConv (gen k i) =
    torusV (HahnSeries.single 1 1 : LaurentSeries R) (HahnSeries.single (-1) 1) i := by
  simp [t0, torusPt_gen]

theorem t0_mem : t0 k R ∈ loopCentralizer k (HH k) R (gam k R) :=
  mem_centralizer k R _ (by rw [t0_apply]; rfl) (by rw [t0_apply]; rfl)

/-- The two characters differ on the centraliser: at `t0` their values are `t` and `t⁻¹`. -/
theorem chi_ne [Nontrivial R] :
    (chi0 k R).comp (Subgroup.subtype (loopCentralizer k (HH k) R (gam k R))) ≠
      (chi1 k R).comp (Subgroup.subtype (loopCentralizer k (HH k) R (gam k R))) := by
  intro h
  have h' := congrArg (fun f : loopCentralizer k (HH k) R (gam k R) →* (LaurentSeries R)ˣ =>
    ((f ⟨t0 k R, t0_mem k R⟩ : (LaurentSeries R)ˣ) : LaurentSeries R)) h
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, chi0_val, chi1_val, t0_apply] at h'
  have h'' := congrArg (fun s : LaurentSeries R => s.coeff 1) h'
  simp [torusV] at h''

end Final

end Sol

namespace Sol

open WithConv TensorProduct HopfAlgebra AlgebraicGeometry

noncomputable section Final2

variable (k : Type) [CommRing k] (R : Type) [CommRing R] [Algebra k R]

/-- The roots, as characters of the centraliser of `γ`. -/
def charOf (α : Bool) : loopCentralizer k (HH k) R (gam k R) →* (LaurentSeries R)ˣ :=
  cond α ((chi0 k R).comp (Subgroup.subtype _)) ((chi1 k R).comp (Subgroup.subtype _))

/-- The root vectors `B` and `C`. -/
def rootVec (α : Bool) : lieAlgebra k (HH k) (LaurentSeries R) :=
  cond α ⟨derOf k 0 1 0, derOf_mem _ _ _⟩ ⟨derOf k 0 0 1, derOf_mem _ _ _⟩

/-- The eigenvalues `1` and `-1`. -/
def eigen (α : Bool) : PowerSeries R := cond α 1 (-1)

theorem rootVec_ne_zero [Nontrivial R] : ∀ α, rootVec k R α ≠ 0 := by
  intro α h
  cases α
  · exact derOf_ne_zero3 _ _ (congrArg Subtype.val h)
  · exact derOf_ne_zero2 _ _ (congrArg Subtype.val h)

theorem charOf_injective [Nontrivial R] : Function.Injective (charOf k R) := by
  intro α β h
  cases α <;> cases β
  · rfl
  · exact absurd h.symm (chi_ne k R)
  · exact absurd h (chi_ne k R)
  · rfl

theorem adjoint_rootVec : ∀ α (t : loopCentralizer k (HH k) R (gam k R)),
    (t : LoopGroup k (HH k) R) • toConv (rootVec k R α).1 =
      toConv (((charOf k R α t : (LaurentSeries R)ˣ) : LaurentSeries R) •
        (rootVec k R α).1) := by
  intro α t
  cases α
  · show (t : LoopGroup k (HH k) R) • toConv (derOf k 0 0 1) =
      toConv ((t.1.val.ofConv (gen k 1)) • derOf k 0 0 1)
    rw [smul_derOf, derOf_smul]
    simp
  · show (t : LoopGroup k (HH k) R) • toConv (derOf k 0 1 0) =
      toConv ((t.1.val.ofConv (gen k 0)) • derOf k 0 1 0)
    rw [smul_derOf, derOf_smul]
    simp

theorem eigen_ne_zero [Nontrivial R] : ∀ α, eigen R α ≠ 0 := by
  intro α
  cases α
  · exact neg_ne_zero.mpr one_ne_zero
  · exact one_ne_zero

theorem bracket_rootVec : ∀ α, toConv (gam k R).1 * toConv (rootVec k R α).1 -
      toConv (rootVec k R α).1 * toConv (gam k R).1 =
      toConv (HahnSeries.ofPowerSeries ℤ R (eigen R α) • (rootVec k R α).1) := by
  intro α
  cases α
  · show toConv (derOf k 1 0 0) * toConv (derOf k 0 0 1) -
      toConv (derOf k 0 0 1) * toConv (derOf k 1 0 0) =
      toConv (HahnSeries.ofPowerSeries ℤ R (-1) • derOf k 0 0 1)
    rw [bracket_derOf, derOf_smul]
    simp
  · show toConv (derOf k 1 0 0) * toConv (derOf k 0 1 0) -
      toConv (derOf k 0 1 0) * toConv (derOf k 1 0 0) =
      toConv (HahnSeries.ofPowerSeries ℤ R 1 • derOf k 0 1 0)
    rw [bracket_derOf, derOf_smul]
    simp

theorem span_rootVec : ∀ X : lieAlgebra k (HH k) (LaurentSeries R),
    ∃! p : lieAlgebra k (HH k) (LaurentSeries R) × (Bool → LaurentSeries R),
      toConv (gam k R).1 * toConv p.1.1 = toConv p.1.1 * toConv (gam k R).1 ∧
      X.1 = p.1.1 + ∑ α, p.2 α • (rootVec k R α).1 := by
  rintro ⟨X, hX⟩
  have hXe := eq_derOf hX
  refine ⟨(⟨derOf k (X (gen k 0)) 0 0, derOf_mem _ _ _⟩,
    fun α => cond α (X (gen k 2)) (X (gen k 3))), ⟨?_, ?_⟩, ?_⟩
  · show toConv (derOf k 1 0 0) * toConv (derOf k (X (gen k 0)) 0 0) =
      toConv (derOf k (X (gen k 0)) 0 0) * toConv (derOf k 1 0 0)
    exact (commute_iff _ _ _).mpr ⟨rfl, rfl⟩
  · rw [Fintype.sum_bool]
    show X = derOf k (X (gen k 0)) 0 0 +
      (X (gen k 2) • derOf k 0 1 0 + X (gen k 3) • derOf k 0 0 1)
    rw [derOf_smul, derOf_smul, derOf_add, derOf_add]
    simpa using hXe
  · rintro ⟨⟨Z, hZ⟩, c⟩ ⟨h1, h2⟩
    have hZe := eq_derOf hZ
    have h1' : toConv (derOf k 1 0 0) * toConv Z = toConv Z * toConv (derOf k 1 0 0) := h1
    rw [Fintype.sum_bool] at h2
    have h2' : X = Z + (c true • derOf k 0 1 0 + c false • derOf k 0 0 1) := h2
    rw [hZe] at h1'
    obtain ⟨hy, hz⟩ := (commute_iff _ _ _).mp h1'
    rw [hy, hz] at hZe
    rw [hXe, hZe, derOf_smul, derOf_smul, derOf_add, derOf_add] at h2'
    obtain ⟨e0, e2, e3⟩ := derOf_inj h2'
    simp only [mul_zero, mul_one, add_zero, zero_add] at e0 e2 e3
    apply Prod.ext
    · apply Subtype.ext
      show Z = derOf k (X (gen k 0)) 0 0
      rw [hZe, e0]
    · funext α
      cases α
      · exact e3.symm
      · exact e2.symm

variable [Nontrivial R]

/-- The root decomposition of `γ`, with the two roots indexed by `Bool`. -/
def rootDec : RootDecomposition k (HH k) R (gam k R) where
  Root := Bool
  character := charOf k R
  rootVector := rootVec k R
  rootVector_ne_zero := rootVec_ne_zero k R
  character_injective := charOf_injective k R
  adjoint_rootVector := adjoint_rootVec k R
  eigenvalue := eigen R
  eigenvalue_ne_zero := eigen_ne_zero R
  bracket_rootVector := bracket_rootVec k R
  span := span_rootVec k R

end Final2

end Sol

theorem GivenExample.solution : GivenExample.target :=
  ⟨ℚ, inferInstance, Sol.HH ℚ, inferInstance, inferInstance, ℚ, inferInstance, Algebra.id ℚ,
    Sol.gam ℚ ℚ, Sol.rootDec ℚ ℚ, inferInstance, Bialgebra.nontrivial ℚ, inferInstance,
    (inferInstance : Nontrivial Bool)⟩

/-- The closed term that `GivenExample.solution` above gives for `RootDecomposition`, read off its
proof term and written out explicitly. -/
noncomputable def example_RootDecomposition :=
  Sol.rootDec ℚ ℚ

end Given_73656eb0

namespace AffineSpringerSanity

section Width

universe u

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- The fibre is defined for every `γ`, not only for regular semisimple `γ` as the source is
taken to have it: at `γ = 0` it is all of `Gr`.
Catalogue: nt-def-affine-springer-fiber-2. -/
theorem affineSpringerFiber_zero : affineSpringerFiber k H R 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨g, rfl, 0, ?_⟩
  have h : g⁻¹ • toConv (0 : lieAlgebra k H (LaurentSeries R)).1 = 0 := by
    show Points.toConvLinear k H (LaurentSeries R) g⁻¹ * toConv _ *
      Points.toConvLinear k H (LaurentSeries R) g⁻¹⁻¹ = 0
    rw [ZeroMemClass.coe_zero, toConv_zero, mul_zero, zero_mul]
  rw [h, ofConv_zero]
  let _ : Module k (LaurentSeries R) := Algebra.toModule
  exact LinearMap.ext fun _ => map_zero (LaurentSeries.ofPowerSeriesAlgHom k R)

/-- At `γ = 0` the type admits a root decomposition with no roots, `Σ = ∅`, for every group:
the type alone does not exclude `γ = 0`, which is non-regular unless `G` is a torus
(regularity of `γ` is not in the type).
Catalogue: nt-con-the-unramified-maximal-torus-t-attached-to-0-and-its-root-sy. -/
theorem exists_rootDecomposition_zero_isEmpty_root :
    ∃ Φ : RootDecomposition.{u} k H R 0, IsEmpty Φ.Root :=
  ⟨{ Root := PEmpty
     character := fun α => α.elim
     rootVector := fun α => α.elim
     rootVector_ne_zero := fun α => α.elim
     character_injective := fun α => α.elim
     adjoint_rootVector := fun α => α.elim
     eigenvalue := fun α => α.elim
     eigenvalue_ne_zero := fun α => α.elim
     bracket_rootVector := fun α => α.elim
     span := fun X => ⟨(X, fun α => α.elim),
       ⟨by simp only [ZeroMemClass.coe_zero, toConv_zero, zero_mul, mul_zero],
         by simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]⟩,
       fun p hp => Prod.ext (Subtype.ext (by
         rw [hp.2, Finset.univ_eq_empty, Finset.sum_empty, add_zero])) (funext fun α => α.elim)⟩ },
    ⟨fun α => PEmpty.elim α⟩⟩

/-- The same at `Sol.HH ℚ` (read as `G_a² ⋊ G_m`; non-commutativity not proved here):
`γ = 0` still carries a root decomposition with `Σ = ∅`.
Catalogue: nt-con-the-unramified-maximal-torus-t-attached-to-0-and-its-root-sy. -/
theorem exists_rootDecomposition_zero_isEmpty_root_sol :
    ∃ Φ : RootDecomposition.{0} ℚ (Given_73656eb0.Sol.HH ℚ) ℚ 0, IsEmpty Φ.Root :=
  exists_rootDecomposition_zero_isEmpty_root ℚ (Given_73656eb0.Sol.HH ℚ) ℚ

end Width

end AffineSpringerSanity

namespace AffineSpringerSanity

section ToConvLinear

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- The linear form of a point `g ∈ G(R)` is `g` itself, read as a `k`-linear map `H → R`. -/
theorem toConvLinear_apply (g : Points k H R) (a : H) :
    (Points.toConvLinear k H R g).ofConv a = (g : WithConv (H →ₐ[k] R)).ofConv a :=
  rfl

/-- `G(R)` embeds into the linear forms: a point is determined by its linear form. -/
theorem toConvLinear_injective : Function.Injective (Points.toConvLinear k H R) := by
  intro g h e
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))
  exact congrArg (fun L : WithConv (LinearForms k H R) => L.ofConv a) e

/-- The unit of `G(R)` goes to the counit `a ↦ ε(a)`. -/
theorem toConvLinear_one_apply (a : H) :
    (Points.toConvLinear k H R 1).ofConv a = algebraMap k R (Coalgebra.counit a) :=
  rfl

/-- The group law of `G(R)` is convolution: for `Δa = Σ a₁ ⊗ a₂` the form of `g h` takes the
value `Σ g(a₁) h(a₂)` at `a`. -/
theorem toConvLinear_mul_apply (g h : Points k H R) (a : H) :
    (Points.toConvLinear k H R (g * h)).ofConv a =
      LinearMap.mul' k R (TensorProduct.map (Points.toConvLinear k H R g).ofConv
        (Points.toConvLinear k H R h).ofConv (Coalgebra.comul a)) := by
  rw [map_mul]
  exact LinearMap.convMul_apply _ _ a

/-- The inverse of a point is its composite with the antipode: `g⁻¹(a) = g(S a)`. -/
theorem toConvLinear_inv_apply (g : Points k H R) (a : H) :
    (Points.toConvLinear k H R g⁻¹).ofConv a =
      (Points.toConvLinear k H R g).ofConv (HopfAlgebra.antipode k a) := by
  have hg : g = Points.ofAlgHom k H (g : WithConv (H →ₐ[k] R)).ofConv :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
  have h : (g⁻¹ : Points k H R) =
      pointsMap k H (g : WithConv (H →ₐ[k] R)).ofConv (universalPoint k H)⁻¹ :=
    (congrArg (fun p : Points k H R => p⁻¹) hg).trans (map_inv _ _).symm
  exact (congrArg (fun p : Points k H R => (Points.toConvLinear k H R p).ofConv a) h).trans rfl

/-- The forms of points are multiplicative and send `1` to `1`. -/
theorem toConvLinear_apply_mul (g : Points k H R) (a b : H) :
    (Points.toConvLinear k H R g).ofConv (a * b) =
      (Points.toConvLinear k H R g).ofConv a * (Points.toConvLinear k H R g).ofConv b ∧
    (Points.toConvLinear k H R g).ofConv 1 = 1 :=
  ⟨map_mul (g : WithConv (H →ₐ[k] R)).ofConv a b, map_one (g : WithConv (H →ₐ[k] R)).ofConv⟩

/-- Not every linear form is a point: over a nontrivial ring the zero form is none. -/
theorem zero_notMem_range_toConvLinear [Nontrivial R] :
    toConv (0 : LinearForms k H R) ∉ Set.range (Points.toConvLinear k H R) := by
  rintro ⟨g, hg⟩
  have h1 := congrArg (fun L : WithConv (LinearForms k H R) => L.ofConv 1) hg
  exact one_ne_zero ((toConvLinear_apply_mul k H R g 1 1).2.symm.trans h1)

/-- The sign character of `{±1}`, as a point of the diagonalisable group `μ₂` with
coordinate ring the group algebra `ℚ[{±1}]`. -/
def sanitySignPoint : Points ℚ (MonoidAlgebra ℚ ℤˣ) ℚ :=
  toUnits (toConv (MonoidAlgebra.lift ℚ ℚ ℤˣ
    ((Int.castRingHom ℚ : ℤ →* ℚ).comp (Units.coeHom ℤ))))

/-- An example: on `μ₂` over `ℚ` the sign point has the linear form with value `-1` at the
group element `-1`, while the unit point has the value `1` there; so the two points have
different linear forms. -/
theorem toConvLinear_signPoint :
    (Points.toConvLinear ℚ (MonoidAlgebra ℚ ℤˣ) ℚ sanitySignPoint).ofConv
        (MonoidAlgebra.of ℚ ℤˣ (-1)) = -1 ∧
      (Points.toConvLinear ℚ (MonoidAlgebra ℚ ℤˣ) ℚ 1).ofConv (MonoidAlgebra.of ℚ ℤˣ (-1)) = 1 ∧
      Points.toConvLinear ℚ (MonoidAlgebra ℚ ℤˣ) ℚ sanitySignPoint ≠
        Points.toConvLinear ℚ (MonoidAlgebra ℚ ℤˣ) ℚ 1 := by
  have h1 : (Points.toConvLinear ℚ (MonoidAlgebra ℚ ℤˣ) ℚ sanitySignPoint).ofConv
      (MonoidAlgebra.of ℚ ℤˣ (-1)) = -1 := by
    show MonoidAlgebra.lift ℚ ℚ ℤˣ ((Int.castRingHom ℚ : ℤ →* ℚ).comp (Units.coeHom ℤ))
      (MonoidAlgebra.of ℚ ℤˣ (-1)) = -1
    rw [MonoidAlgebra.lift_of]
    simp
  have h2 : (Points.toConvLinear ℚ (MonoidAlgebra ℚ ℤˣ) ℚ 1).ofConv
      (MonoidAlgebra.of ℚ ℤˣ (-1)) = 1 := by
    rw [toConvLinear_one_apply]
    simp
  refine ⟨h1, h2, fun h => ?_⟩
  rw [h, h2] at h1
  norm_num at h1

end ToConvLinear

end AffineSpringerSanity
