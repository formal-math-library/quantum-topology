import Canon.RepresentationTheory.GeometricLanglands.Oper.MiuraFiber
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian

namespace MiuraFiberSanity

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The trivial cocharacter `𝔾_m → G`. -/
def trivialCocharacter : H →ₐc[k] LaurentPolynomial k :=
  (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H)

/-- `t^0 = 1` in the loop group. -/
theorem tPow_trivial : tPow k H (trivialCocharacter k H) = 1 :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
    (LaurentPolynomial.toLaurentSeriesAlgHom k).commutes _))

/-- Every arc fixes the base point `G(O)` of `Gr_G`. -/
theorem arc_smul_one (g : ArcGroup k H k) :
    ArcGroup.toLoopGroup k H k g • (QuotientGroup.mk 1 : AffineGrassmannian k H k) =
      QuotientGroup.mk 1 := by
  change (QuotientGroup.mk (ArcGroup.toLoopGroup k H k g * 1) : AffineGrassmannian k H k) =
    QuotientGroup.mk 1
  exact QuotientGroup.eq.mpr ⟨g⁻¹, by simp only [map_inv, mul_one]⟩

/-- For `G = 𝔾_m` (commutative) every arc fixes every point of `Gr_G`. -/
theorem gm_arc_smul (g : ArcGroup k (LaurentPolynomial k) k)
    (b : LoopGroup k (LaurentPolynomial k) k) :
    ArcGroup.toLoopGroup k _ k g • (QuotientGroup.mk b : AffineGrassmannian k _ k) =
      QuotientGroup.mk b := by
  change (QuotientGroup.mk (ArcGroup.toLoopGroup k _ k g * b) :
    AffineGrassmannian k (LaurentPolynomial k) k) = QuotientGroup.mk b
  rw [mul_comm]
  exact QuotientGroup.mk_mul_of_mem b ⟨g, rfl⟩

/-- For `G = 𝔾_m` over a nontrivial ring, the point `t` is not the base point: `t ∉ k[[t]]^×`. -/
theorem tPow_gm_ne [Nontrivial k] :
    (QuotientGroup.mk (tPow k (LaurentPolynomial k) (BialgHom.id k _)) :
      AffineGrassmannian k (LaurentPolynomial k) k) ≠ QuotientGroup.mk 1 := by
  intro hmem
  obtain ⟨g, hg⟩ := QuotientGroup.eq.mp hmem.symm
  rw [inv_one, one_mul] at hg
  have hT := congrArg (fun u : LoopGroup k (LaurentPolynomial k) k =>
    (u : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)).ofConv (LaurentPolynomial.T 1)) hg
  let φ : LaurentPolynomial k →ₐ[k] PowerSeries k :=
    (g : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)).ofConv
  change HahnSeries.ofPowerSeries ℤ k (φ (LaurentPolynomial.T 1)) =
    LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T 1) at hT
  have hc : PowerSeries.constantCoeff (φ (LaurentPolynomial.T 1)) = 0 := by
    have h1 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (φ (LaurentPolynomial.T 1)) 0
    rw [Nat.cast_zero, hT, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    rw [← h1, LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T,
      AddMonoidAlgebra.lift_single]
    rw [Algebra.smul_def, map_one, one_mul]
    exact HahnSeries.coeff_single_of_ne (by decide)
  have hu : φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]
    simp only [Int.reduceNeg, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  have := congrArg PowerSeries.constantCoeff hu
  simp only [Int.reduceNeg, map_mul, hc, zero_mul, PowerSeries.constantCoeff_one,
    zero_ne_one] at this

/-- A constant arc reduces modulo `t` to itself (`G → G(O) → G` is the identity). -/
theorem reduction_constantArc (g : Points k H k) :
    ArcGroup.reduction k H (constantArc k H g) = g := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
  show PowerSeries.constantCoeff (PowerSeries.C (R := k) ((g : WithConv (H →ₐ[k] k)).ofConv x)) = _
  exact PowerSeries.constantCoeff_C _

/-- Degenerate case: `L_0` is the base point `G(O)`. -/
theorem tPowPoint_trivial :
    tPowPoint k H (trivialCocharacter k H) = QuotientGroup.mk 1 := by
  rw [tPowPoint, tPow_trivial]

/-- `L_λ ∈ Gr^λ = G_O · L_λ`. -/
theorem tPowPoint_mem_cartanOrbit (lam : H →ₐc[k] LaurentPolynomial k) :
    tPowPoint k H lam ∈ cartanOrbit k H lam := by
  refine ⟨1, ?_⟩
  show QuotientGroup.mk (ArcGroup.toLoopGroup k H k 1 * tPow k H lam) = _
  rw [map_one, one_mul]
  rfl

/-- For `G = 𝔾_m`, `L_{id} = [t]` is not `L_0`, the base point. -/
theorem tPowPoint_gm_ne [Nontrivial k] :
    tPowPoint k (LaurentPolynomial k) (BialgHom.id k _) ≠
      tPowPoint k (LaurentPolynomial k) (trivialCocharacter k _) := by
  rw [tPowPoint_trivial]
  exact tPow_gm_ne k

/-- Degenerate case: every point is fixed by the trivial subgroup. -/
theorem torusFixedPoints_bot : torusFixedPoints k H ⊥ = Set.univ :=
  Set.eq_univ_of_forall fun x t ht => by
    rw [Subgroup.mem_bot.mp ht, map_one, map_one, one_smul]

/-- The base point `L_0` is fixed by every subgroup `T ⊆ G(k)`. -/
theorem tPowPoint_trivial_mem_torusFixedPoints (T : Subgroup (Points k H k)) :
    tPowPoint k H (trivialCocharacter k H) ∈ torusFixedPoints k H T := by
  rw [tPowPoint_trivial]
  exact fun t _ => arc_smul_one k H _

/-- For `G = T = 𝔾_m` every point of `Gr_G` is `T`-fixed. -/
theorem torusFixedPoints_gm :
    torusFixedPoints k (LaurentPolynomial k) ⊤ = Set.univ :=
  Set.eq_univ_of_forall fun x t _ => by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
    exact gm_arc_smul k _ b

/-- The `T`-fixed points are Mathlib's `MulAction.fixedPoints` of the image of `T` in `G(K)`
(constant arcs). -/
theorem torusFixedPoints_eq_fixedPoints (T : Subgroup (Points k H k)) :
    torusFixedPoints k H T = MulAction.fixedPoints
      (T.map ((ArcGroup.toLoopGroup k H k).comp (constantArc k H))) (AffineGrassmannian k H k) := by
  ext x
  constructor
  · rintro h ⟨_, t, ht, rfl⟩
    exact h t ht
  · intro h t ht
    exact h ⟨_, t, ht, rfl⟩

variable (lam : H →ₐc[k] LaurentPolynomial k)

/-- The source's formula: `P_χ⁻ = {g ∈ G : t_{-χ} g t_χ ∈ G(O)}`. -/
theorem mem_orbitParabolic_iff (g : Points k H k) :
    g ∈ orbitParabolic k H lam ↔
      (tPow k H lam)⁻¹ * ArcGroup.toLoopGroup k H k (constantArc k H g) * tPow k H lam ∈
        (ArcGroup.toLoopGroup k H k).range := by
  change ArcGroup.toLoopGroup k H k (constantArc k H g) • tPowPoint k H lam =
    tPowPoint k H lam ↔ _
  rw [tPowPoint, MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm, QuotientGroup.eq, mul_assoc]

/-- `P_χ⁻` is the stabiliser in `G` (constant arcs) of the class of `t^χ`. -/
theorem orbitParabolic_eq_comap_stabilizer :
    orbitParabolic k H lam =
      (MulAction.stabilizer (LoopGroup k H k)
        (QuotientGroup.mk (tPow k H lam) : AffineGrassmannian k H k)).comap
        ((ArcGroup.toLoopGroup k H k).comp (constantArc k H)) :=
  rfl

/-- `P_χ⁻` lies in the image `P_x` of `Stab_{G(O)}([χ])` modulo `t`. -/
theorem orbitParabolic_le_stabilizerImage :
    orbitParabolic k H lam ≤ stabilizerImage k H (tPowPoint k H lam) :=
  fun g hg => ⟨constantArc k H g, hg, reduction_constantArc k H g⟩

/-- Degenerate case: `P_0⁻ = G`. -/
theorem orbitParabolic_trivial : orbitParabolic k H (trivialCocharacter k H) = ⊤ :=
  eq_top_iff.mpr fun g _ => by
    change ArcGroup.toLoopGroup k H k (constantArc k H g) •
      tPowPoint k H (trivialCocharacter k H) = _
    rw [tPowPoint_trivial]
    exact arc_smul_one k H _

/-- `L_χ` is `T`-fixed exactly when `T ⊆ P_χ⁻`: the `T`-fixed points are not all of `Gr_G`
once `T ⊄ P_χ⁻`. -/
theorem tPowPoint_mem_torusFixedPoints_iff (T : Subgroup (Points k H k)) :
    tPowPoint k H lam ∈ torusFixedPoints k H T ↔ T ≤ orbitParabolic k H lam :=
  Iff.rfl

/-- The orbit map does not depend on the representative: `gP_χ⁻ ↦ g·[χ]` for every `g`. -/
theorem flagToOrbit_mk (g : Points k H k) :
    flagToOrbit k H lam (QuotientGroup.mk g : FlagVariety (orbitParabolic k H lam)) =
      ArcGroup.toLoopGroup k H k (constantArc k H g) • tPowPoint k H lam := by
  have h : ArcGroup.toLoopGroup k H k (constantArc k H
      ((Quotient.out (QuotientGroup.mk g : FlagVariety (orbitParabolic k H lam)))⁻¹ * g)) •
      tPowPoint k H lam = tPowPoint k H lam :=
    QuotientGroup.eq.mp
      (QuotientGroup.out_eq' (QuotientGroup.mk g : FlagVariety (orbitParabolic k H lam)))
  rw [map_mul, map_mul, map_inv, map_inv, mul_smul, inv_smul_eq_iff] at h
  exact h.symm

/-- `G/P_χ⁻ → Gr_G` is injective. -/
theorem flagToOrbit_injective : Function.Injective (flagToOrbit k H lam) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [flagToOrbit_mk, flagToOrbit_mk] at hxy
  refine QuotientGroup.eq.mpr ?_
  change ArcGroup.toLoopGroup k H k (constantArc k H (a⁻¹ * b)) • tPowPoint k H lam =
    tPowPoint k H lam
  rw [map_mul, map_mul, map_inv, map_inv, mul_smul, ← hxy, inv_smul_smul]

/-- `orb_χ` is the image of `G/P_χ⁻`, so `orb_χ ≅ G/P_χ⁻`. -/
theorem constantOrbit_eq_range_flagToOrbit :
    constantOrbit k H lam = Set.range (flagToOrbit k H lam) := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk g, flagToOrbit_mk k H lam g⟩
  · rintro ⟨y, rfl⟩
    exact ⟨Quotient.out y, rfl⟩

/-- `orb_χ ⊆ Orb_χ`. -/
theorem constantOrbit_subset_cartanOrbit : constantOrbit k H lam ⊆ cartanOrbit k H lam := by
  rintro _ ⟨g, rfl⟩
  exact ⟨constantArc k H g, rfl⟩

/-- `orb_χ` is Mathlib's `MulAction.orbit` of `[χ]` under the image of `G(k)` in `G(K)`. -/
theorem constantOrbit_eq_orbit :
    constantOrbit k H lam = MulAction.orbit
      ((ArcGroup.toLoopGroup k H k).comp (constantArc k H)).range (tPowPoint k H lam) := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨⟨_, g, rfl⟩, rfl⟩
  · rintro ⟨⟨_, g, rfl⟩, rfl⟩
    exact ⟨g, rfl⟩

/-- `orb_0` is the base point. -/
theorem constantOrbit_trivial :
    constantOrbit k H (trivialCocharacter k H) = {QuotientGroup.mk 1} := by
  ext x
  simp only [constantOrbit, tPowPoint_trivial, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact arc_smul_one k H _
  · rintro rfl
    exact ⟨1, by simp only [map_one, one_smul]⟩

/-- For `G = 𝔾_m`, `orb_{id} = {L_{id}}` (not the base point, by `tPowPoint_gm_ne`). -/
theorem constantOrbit_gm :
    constantOrbit k (LaurentPolynomial k) (BialgHom.id k _) =
      {tPowPoint k (LaurentPolynomial k) (BialgHom.id k _)} := by
  ext x
  simp only [constantOrbit, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact gm_arc_smul k _ _
  · rintro rfl
    exact ⟨1, by simp only [map_one, one_smul]⟩

/-- For `G = 𝔾_m`, `G/P_{id}⁻` (a point) goes to `L_{id}`. -/
theorem flagToOrbit_gm
    (x : FlagVariety (orbitParabolic k (LaurentPolynomial k) (BialgHom.id k _))) :
    flagToOrbit k _ (BialgHom.id k _) x = tPowPoint k (LaurentPolynomial k) (BialgHom.id k _) :=
  gm_arc_smul k _ _

/-- `G/P_χ⁻ → Orb_χ` is the orbit map `G/P_χ⁻ → Gr_G`, corestricted. -/
theorem coe_flagToCartanOrbit (x : FlagVariety (orbitParabolic k H lam)) :
    (flagToCartanOrbit k H lam x : AffineGrassmannian k H k) = flagToOrbit k H lam x := by
  show (QuotientGroup.mk (ArcGroup.toLoopGroup k H k (constantArc k H (Quotient.out x)) *
    tPow k H lam) : AffineGrassmannian k H k) =
      ArcGroup.toLoopGroup k H k (constantArc k H (Quotient.out x)) • tPowPoint k H lam
  exact (MulAction.Quotient.smul_mk (ArcGroup.toLoopGroup k H k).range
    (ArcGroup.toLoopGroup k H k (constantArc k H (Quotient.out x))) (tPow k H lam)).symm

/-- `G/P_χ⁻ → Orb_χ` does not depend on the representative: `gP_χ⁻ ↦ g t^χ G(O)`. -/
theorem flagToCartanOrbit_mk (g : Points k H k) :
    (flagToCartanOrbit k H lam (QuotientGroup.mk g) : AffineGrassmannian k H k) =
      QuotientGroup.mk (ArcGroup.toLoopGroup k H k (constantArc k H g) * tPow k H lam) := by
  rw [coe_flagToCartanOrbit, flagToOrbit_mk]
  exact MulAction.Quotient.smul_mk _ _ _

/-- `G/P_χ⁻ → Orb_χ` is injective. -/
theorem flagToCartanOrbit_injective : Function.Injective (flagToCartanOrbit k H lam) :=
  fun x y h => flagToOrbit_injective k H lam (by
    rw [← coe_flagToCartanOrbit, ← coe_flagToCartanOrbit, h])

/-- For `G = 𝔾_m`, `G/P_{id}⁻ → Orb_{id}` lands on `L_{id}`. -/
theorem coe_flagToCartanOrbit_gm
    (x : FlagVariety (orbitParabolic k (LaurentPolynomial k) (BialgHom.id k _))) :
    (flagToCartanOrbit k _ (BialgHom.id k _) x : AffineGrassmannian k (LaurentPolynomial k) k) =
      tPowPoint k (LaurentPolynomial k) (BialgHom.id k _) := by
  rw [coe_flagToCartanOrbit]
  exact flagToOrbit_gm k x

/-- For a torus, `Orb_χ` is closed and `G/P_χ⁻ → Orb_χ` is a bijection. -/
theorem flagToCartanOrbit_bijective_gm :
    Function.Bijective (flagToCartanOrbit k (LaurentPolynomial k) (BialgHom.id k _)) := by
  refine ⟨flagToCartanOrbit_injective k _ _, ?_⟩
  rintro ⟨_, g, rfl⟩
  refine ⟨QuotientGroup.mk 1, Subtype.ext ?_⟩
  rw [coe_flagToCartanOrbit_gm]
  exact ((MulAction.Quotient.smul_mk _ _ _).symm.trans (gm_arc_smul k g _)).symm

end MiuraFiberSanity

