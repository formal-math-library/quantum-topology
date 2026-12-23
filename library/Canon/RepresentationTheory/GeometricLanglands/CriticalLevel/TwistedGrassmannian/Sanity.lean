import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.TwistedGrassmannian

universe u

noncomputable section

open MulOpposite

namespace AlgebraicGeometry.AffineGrassmannian

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R]

/-- A frame `φ` of `P` identifies `Gr_{G,P,x}` with `Gr_G`, `h G(O) ↦ [φ, h G(O)]`.
Catalogue: rt-con-twisted-affine-grassmannian. -/
theorem Twisted.mk_bijective (P : DiscTorsor k H R) (φ : P.Frame) :
    Function.Bijective (Twisted.mk φ : AffineGrassmannian k H R → Twisted P) := by
  constructor
  · intro y y' hyy
    obtain ⟨g, h₁, h₂⟩ := Quotient.exact
      (s := MulAction.twistSetoid (ArcGroup k H R) P.Frame (AffineGrassmannian k H R)) hyy
    have hg : g = 1 := op_injective
      (smul_right_cancel φ (h₁.symm.trans (one_smul (ArcGroup k H R)ᵐᵒᵖ φ).symm) : op g = op 1)
    change y' = g • y at h₂
    rw [h₂, hg, one_smul]
  · intro z
    refine Quotient.inductionOn
      (s := MulAction.twistSetoid (ArcGroup k H R) P.Frame (AffineGrassmannian k H R)) z ?_
    rintro ⟨ψ, y⟩
    obtain ⟨g, hg⟩ : ∃ g : ArcGroup k H R, ψ = op g • φ :=
      ⟨unop (ψ /ₛ φ), by rw [op_unop, sdiv_smul]⟩
    exact ⟨g • y, (Quotient.sound
      (s := MulAction.twistSetoid (ArcGroup k H R) P.Frame (AffineGrassmannian k H R))
      (a := (ψ, y)) (b := (φ, g • y)) ⟨g, hg, rfl⟩).symm⟩

/-- Changing the frame `φ` of `P` to `φ g` (`g ∈ G(O)`) is absorbed by left translation in
`Gr_G`: `[φ g, h G(O)] = [φ, g h G(O)]`.
Catalogue: rt-con-twisted-affine-grassmannian. -/
theorem Twisted.mk_smul_frame (P : DiscTorsor k H R) (φ : P.Frame) (g : ArcGroup k H R)
    (h : LoopGroup k H R) :
    Twisted.mk (op g • φ) (QuotientGroup.mk h : AffineGrassmannian k H R) =
      Twisted.mk φ (QuotientGroup.mk (ArcGroup.toLoopGroup k H R g * h)) :=
  Quotient.sound ⟨g, rfl, rfl⟩

/-- The unmodified pair `(P, id)` is a single point of `Gr_{G,P,x}`: `[φ, 1] = [ψ, 1]` for all
frames `φ`, `ψ`.
Catalogue: rt-con-twisted-affine-grassmannian. -/
theorem Twisted.mk_one_eq (P : DiscTorsor k H R) (φ ψ : P.Frame) :
    Twisted.mk φ (QuotientGroup.mk 1 : AffineGrassmannian k H R) =
      Twisted.mk ψ (QuotientGroup.mk 1) := by
  obtain ⟨g, hg⟩ : ∃ g : ArcGroup k H R, ψ = op g • φ :=
    ⟨unop (ψ /ₛ φ), by rw [op_unop, sdiv_smul]⟩
  rw [hg, Twisted.mk_smul_frame, mul_one]
  exact congrArg _ (QuotientGroup.eq.mpr ⟨g, by rw [inv_one, one_mul]⟩)

/-- If no connection form is regular, there are no monodromy-free opers.
Catalogue: rt-con-twisted-affine-grassmannian. -/
theorem MonodromyFreeOper.isEmpty_of_regular_eq_empty (P : DiscTorsor k H R)
    (C : GaugeData k H R) (B : Set P.Frame) (hC : C.regular = ∅) :
    IsEmpty (MonodromyFreeOper P C B) :=
  ⟨fun ⟨_, _, _, _, hm⟩ => by rw [hC] at hm; exact hm⟩

/-- The trivial `G`-bundle on `D_x`: frames `G(O)`, a torsor under right multiplication, with
`φ /ₛ ψ = op (ψ⁻¹ φ)`. -/
abbrev trivialDiscTorsor : DiscTorsor k H R where
  Frame := ArcGroup k H R
  torsor :=
    { toMulAction := inferInstance
      sdiv φ ψ := op (ψ⁻¹ * φ)
      nonempty := ⟨1⟩
      sdiv_smul' φ ψ := by rw [op_smul_eq_mul, mul_inv_cancel_left]
      smul_sdiv' g φ := by rw [smul_eq_mul_unop, inv_mul_cancel_left, op_unop] }

/-- The lattice gauge data: forms the points of `Gr_G`, translated by `G(K)`; the base point is
the only regular form, `x` the only oper form. -/
abbrev latticeGaugeData (x : AffineGrassmannian k H R) : GaugeData k H R where
  Conn := AffineGrassmannian k H R
  regular := {QuotientGroup.mk 1}
  arc_smul_mem_regular g A hA := by
    rw [Set.mem_singleton_iff] at hA ⊢
    rw [hA, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact QuotientGroup.eq.mpr ⟨g⁻¹, by rw [map_inv, mul_one]⟩
  operForm := {x}

/-- The lattice oper on the trivial bundle: form `h G(O)` in the frame `1` (the only `B`-frame). -/
def latticeOper (h : LoopGroup k H R) :
    OperConnection (trivialDiscTorsor (k := k) (H := H) (R := R))
      (latticeGaugeData (QuotientGroup.mk h)) {(1 : ArcGroup k H R)} where
  form φ := (ArcGroup.toLoopGroup k H R φ)⁻¹ • (QuotientGroup.mk h : AffineGrassmannian k H R)
  form_smul φ g := by
    change (ArcGroup.toLoopGroup k H R (φ * g))⁻¹ • (QuotientGroup.mk h : AffineGrassmannian k H R)
      = (ArcGroup.toLoopGroup k H R g)⁻¹ • (ArcGroup.toLoopGroup k H R φ)⁻¹ • _
    rw [map_mul, mul_inv_rev, mul_smul]
  form_mem_operForm φ hφ := by
    obtain rfl : φ = 1 := hφ
    change (ArcGroup.toLoopGroup k H R 1)⁻¹ • (QuotientGroup.mk h : AffineGrassmannian k H R)
      = QuotientGroup.mk h
    rw [map_one, inv_one, one_smul]

/-- Gauge data need not be `G(K)`-stable: the points of `Gr_G`, translated by `G(K)`, with the
base point as the only regular form (stable under `G(O)` only) and `x` the only oper form.
Catalogue: rt-con-twisted-affine-grassmannian. -/
theorem GaugeData.exists_lattice (x : AffineGrassmannian k H R) :
    ∃ C : GaugeData k H R, ∃ e : C.Conn ≃ AffineGrassmannian k H R,
      (∀ A, A ∈ C.regular ↔ e A = QuotientGroup.mk 1) ∧
      (∀ (g : LoopGroup k H R) A, e (g • A) = g • e A) ∧ (∀ A, A ∈ C.operForm ↔ e A = x) :=
  ⟨{ Conn := AffineGrassmannian k H R
     regular := {QuotientGroup.mk 1}
     arc_smul_mem_regular := fun g A hA => by
       rw [Set.mem_singleton_iff] at hA ⊢
       rw [hA, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
       exact QuotientGroup.eq.mpr ⟨g⁻¹, by rw [map_inv, mul_one]⟩
     operForm := {x} }, Equiv.refl _, fun _ => Iff.rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩

/-- The oper form is imposed in the `B`-frames only: on the trivial bundle, the connection with
form `φ⁻¹ · h G(O)` in the frame `φ` is of oper form for `B = {1}` and oper forms `{h G(O)}`,
though its form in the frame `φ` is not `h G(O)` unless `φ h G(O) = h G(O)`.
Catalogue: rt-con-twisted-affine-grassmannian. -/
theorem OperConnection.exists_lattice (h : LoopGroup k H R) :
    ∃ A : OperConnection (trivialDiscTorsor (k := k) (H := H) (R := R))
        (latticeGaugeData (QuotientGroup.mk h)) {(1 : ArcGroup k H R)},
      ∀ φ : ArcGroup k H R, A.form φ =
        (ArcGroup.toLoopGroup k H R φ)⁻¹ • (QuotientGroup.mk h : AffineGrassmannian k H R) :=
  ⟨{ form := fun φ =>
       (ArcGroup.toLoopGroup k H R φ)⁻¹ • (QuotientGroup.mk h : AffineGrassmannian k H R)
     form_smul := fun φ g => by
       change (ArcGroup.toLoopGroup k H R (φ * g))⁻¹ •
         (QuotientGroup.mk h : AffineGrassmannian k H R) =
         (ArcGroup.toLoopGroup k H R g)⁻¹ • (ArcGroup.toLoopGroup k H R φ)⁻¹ • _
       rw [map_mul, mul_inv_rev, mul_smul]
     form_mem_operForm := fun φ hφ => by
       obtain rfl : φ = 1 := hφ
       change (ArcGroup.toLoopGroup k H R 1)⁻¹ •
         (QuotientGroup.mk h : AffineGrassmannian k H R) = QuotientGroup.mk h
       rw [map_one, inv_one, one_smul] }, fun _ => rfl⟩

/-- The lattice oper with form `h G(O)` is regular exactly at the modification `[1, h G(O)]`.
Catalogue: rt-con-twisted-affine-grassmannian. -/
theorem latticeOper_isRegularAt_iff (h : LoopGroup k H R) (y : AffineGrassmannian k H R) :
    (latticeOper h).IsRegularAt (Twisted.mk (P := trivialDiscTorsor) (1 : ArcGroup k H R) y) ↔
      y = QuotientGroup.mk h := by
  constructor
  · rintro ⟨φ, h', heq, hreg⟩
    obtain ⟨g, hg1, hg2⟩ := Quotient.exact
      (s := MulAction.twistSetoid (ArcGroup k H R)
        (trivialDiscTorsor (k := k) (H := H) (R := R)).Frame (AffineGrassmannian k H R)) heq
    change (1 : ArcGroup k H R) = φ * g at hg1
    change (QuotientGroup.mk h' : AffineGrassmannian k H R) = ArcGroup.toLoopGroup k H R g • y
      at hg2
    change h'⁻¹ • (ArcGroup.toLoopGroup k H R φ)⁻¹ • (QuotientGroup.mk h : AffineGrassmannian k H R)
      = QuotientGroup.mk 1 at hreg
    have e1 : (QuotientGroup.mk h : AffineGrassmannian k H R) =
        (ArcGroup.toLoopGroup k H R φ * h') • QuotientGroup.mk 1 := by
      rw [← hreg]
      simp only [smul_smul, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, one_smul]
    calc y = ArcGroup.toLoopGroup k H R (φ * g) • y := by rw [← hg1, map_one, one_smul]
      _ = ArcGroup.toLoopGroup k H R φ • (QuotientGroup.mk h' : AffineGrassmannian k H R) := by
        rw [map_mul, mul_smul, hg2]
      _ = QuotientGroup.mk h := by
        rw [e1]
        simp only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  · rintro rfl
    refine ⟨1, h, rfl, ?_⟩
    change h⁻¹ • (ArcGroup.toLoopGroup k H R 1)⁻¹ •
      (QuotientGroup.mk h : AffineGrassmannian k H R) = QuotientGroup.mk 1
    rw [map_one, inv_one, one_smul, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]

/-- The modification `[1, h G(O)]` lies over the lattice oper in `Op^{mon-free}`.
Catalogue: rt-con-twisted-affine-grassmannian. -/
theorem latticeOper_mem_range_toTwisted (h : LoopGroup k H R) :
    ∃ p : MonodromyFreeOper trivialDiscTorsor (latticeGaugeData (QuotientGroup.mk h))
        {(1 : ArcGroup k H R)},
      p.1.1 = latticeOper h ∧ p.toTwisted = Twisted.mk (P := trivialDiscTorsor)
        (1 : ArcGroup k H R) (QuotientGroup.mk h) :=
  ⟨⟨(latticeOper h, Twisted.mk (P := trivialDiscTorsor) (1 : ArcGroup k H R)
    (QuotientGroup.mk h)), (latticeOper_isRegularAt_iff h _).mpr rfl⟩, rfl, rfl⟩

/-- Every monodromy-free oper over the lattice oper maps to the modification `[1, h G(O)]`.
Catalogue: rt-con-twisted-affine-grassmannian. -/
theorem toTwisted_eq_of_latticeOper (h : LoopGroup k H R)
    (p : MonodromyFreeOper trivialDiscTorsor (latticeGaugeData (QuotientGroup.mk h))
      {(1 : ArcGroup k H R)}) (hp : p.1.1 = latticeOper h) :
    p.toTwisted = Twisted.mk (P := trivialDiscTorsor) (1 : ArcGroup k H R)
      (QuotientGroup.mk h) := by
  obtain ⟨y, hy⟩ := (Twisted.mk_bijective trivialDiscTorsor (1 : ArcGroup k H R)).2 p.1.2
  have hreg := p.2
  rw [hp, ← hy, latticeOper_isRegularAt_iff] at hreg
  change p.1.2 = _
  rw [← hy, hreg]

namespace GmModel

open HopfAlgebra

/-- `(fg)(T) = f(T) g(T)` in `𝔾_m(S)`. -/
theorem gm_ofConv_mul {S : Type} [CommRing S] {_ : Algebra ℚ S}
    (f g : Points ℚ (LaurentPolynomial ℚ) S) :
    (f * g).val.ofConv (LaurentPolynomial.T 1) =
      f.val.ofConv (LaurentPolynomial.T 1) * g.val.ofConv (LaurentPolynomial.T 1) := by
  simp only [Units.val_mul, AlgHom.convMul_def, AlgHom.coe_comp, Function.comp_apply,
    Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

/-- `1(T) = 1` in `𝔾_m(S)`. -/
theorem gm_ofConv_one {S : Type} [CommRing S] {_ : Algebra ℚ S} :
    (1 : Points ℚ (LaurentPolynomial ℚ) S).val.ofConv (LaurentPolynomial.T 1) = 1 := by
  simp only [Units.val_one, AlgHom.convOne_apply, LaurentPolynomial.counit_T, map_one]

/-- The value `g(T) ∈ Sˣ` of a point `g ∈ 𝔾_m(S)`, a group homomorphism `𝔾_m(S) → Sˣ`. -/
def gmEv {S : Type} [CommRing S] {_ : Algebra ℚ S} : Points ℚ (LaurentPolynomial ℚ) S →* Sˣ where
  toFun g :=
    ⟨g.val.ofConv (LaurentPolynomial.T 1), (g⁻¹).val.ofConv (LaurentPolynomial.T 1),
      by rw [← gm_ofConv_mul, mul_inv_cancel, gm_ofConv_one],
      by rw [← gm_ofConv_mul, inv_mul_cancel, gm_ofConv_one]⟩
  map_one' := Units.ext gm_ofConv_one
  map_mul' f g := Units.ext (gm_ofConv_mul f g)

/-- The Euler derivation `θ = t d/dt` of `ℚ((t))`: `θ (∑ aₙ tⁿ) = ∑ n aₙ tⁿ`. -/
def theta (f : LaurentSeries ℚ) : LaurentSeries ℚ where
  coeff n := (n : ℚ) * f.coeff n
  isPWO_support' := f.isPWO_support.mono (Function.support_mul_subset_right _ _)

theorem theta_coeff (f : LaurentSeries ℚ) (n : ℤ) : (theta f).coeff n = n * f.coeff n := rfl

theorem theta_one : theta 1 = 0 := by
  ext n
  rw [theta_coeff, HahnSeries.coeff_one, HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h, Int.cast_zero, zero_mul]
  · rw [mul_zero]

/-- The Leibniz rule `θ(fg) = θf g + f θg`. -/
theorem theta_mul (f g : LaurentSeries ℚ) : theta (f * g) = theta f * g + f * theta g := by
  ext n
  have hf : (theta f).support ⊆ f.support := Function.support_mul_subset_right _ _
  have hg : (theta g).support ⊆ g.support := Function.support_mul_subset_right _ _
  rw [theta_coeff, HahnSeries.coeff_add, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_left' f.isPWO_support hf,
    HahnSeries.coeff_mul_right' g.isPWO_support hg, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  obtain ⟨-, -, hij⟩ := Finset.mem_antidiagonal.mp hij
  rw [theta_coeff, theta_coeff, ← hij, Int.cast_add]
  ring

/-- The logarithmic derivative `θu/u` of a unit of `ℚ((t))`. -/
def dlog (u : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ := theta u * ↑u⁻¹

theorem dlog_one : dlog 1 = 0 := by
  rw [dlog, Units.val_one, theta_one, zero_mul]

theorem dlog_mul (u v : (LaurentSeries ℚ)ˣ) : dlog (u * v) = dlog u + dlog v := by
  have hu : (u : LaurentSeries ℚ) * ↑u⁻¹ = 1 := u.mul_inv
  have hv : (v : LaurentSeries ℚ) * ↑v⁻¹ = 1 := v.mul_inv
  rw [dlog, dlog, dlog, Units.val_mul, theta_mul, mul_inv_rev, Units.val_mul]
  linear_combination (theta u * ↑u⁻¹) * hv + (theta v * ↑v⁻¹) * hu

/-- The gauge action of `𝔾_m(ℚ((t)))` on the connection forms `B dt/t` of the trivial
`𝔾_m`-bundle over `D_x^×`: `g · (d + B dt/t) = g (d + B dt/t) g⁻¹ = d + (B - θg/g) dt/t`. -/
abbrev gmGauge : MulAction (LoopGroup ℚ (LaurentPolynomial ℚ) ℚ) (LaurentSeries ℚ) where
  smul g B := B - dlog (gmEv g)
  one_smul B := show B - dlog (gmEv 1) = B by rw [map_one, dlog_one, sub_zero]
  mul_smul g h B := show B - dlog (gmEv (g * h)) = B - dlog (gmEv h) - dlog (gmEv g) by
    rw [map_mul, dlog_mul]; abel

attribute [local instance] gmGauge

/-- A product `x y` with `x ∈ t ℚ[[t]]` and `y ∈ ℚ[[t]]` lies in `t ℚ[[t]]`. -/
theorem coeff_mul_eq_zero {x y : LaurentSeries ℚ} (hx : ∀ n ≤ 0, x.coeff n = 0)
    (hy : ∀ n < 0, y.coeff n = 0) (n : ℤ) (hn : n ≤ 0) : (x * y).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  obtain ⟨hi, hj, hij⟩ := Finset.mem_antidiagonal.mp hij
  have hi' : 0 < ij.1 := lt_of_not_ge fun h => hi (hx _ h)
  have hj' : 0 ≤ ij.2 := le_of_not_gt fun h => hj (hy _ h)
  omega

/-- `θ` maps `ℚ[[t]]` into `t ℚ[[t]]`. -/
theorem theta_coe_coeff (p : PowerSeries ℚ) (n : ℤ) (hn : n ≤ 0) :
    (theta (p : LaurentSeries ℚ)).coeff n = 0 := by
  rw [theta_coeff, PowerSeries.coeff_coe]
  rcases hn.lt_or_eq with h | rfl
  · rw [if_pos h, mul_zero]
  · rw [Int.cast_zero, zero_mul]

/-- The gauge data of the trivial `𝔾_m`-bundle over `D_x^×`, `x` a `ℚ`-point: connection forms
`d + B dt/t`, `B ∈ ℚ((t))`, with the gauge action `B ↦ B - θg/g` of `𝔾_m(ℚ((t)))`; the regular
forms are `B ∈ t ℚ[[t]]` (`d + A dt`, `A ∈ ℚ[[t]]`); for the torus `𝔾_m` (`p₋₁ = 0`, `𝔟 = 𝔤`)
every form is of standard oper form.
Catalogue: rt-con-twisted-affine-grassmannian. -/
def gaugeData : GaugeData ℚ (LaurentPolynomial ℚ) ℚ where
  Conn := LaurentSeries ℚ
  gauge := gmGauge
  regular := {B | ∀ n ≤ 0, B.coeff n = 0}
  arc_smul_mem_regular g B hB n hn := by
    change (B - dlog (gmEv (ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ g))).coeff n = 0
    rw [HahnSeries.coeff_sub, hB n hn, zero_sub, neg_eq_zero]
    change (theta ((gmEv g : PowerSeries ℚ) : LaurentSeries ℚ) *
      ((↑(gmEv g)⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ)).coeff n = 0
    refine coeff_mul_eq_zero (theta_coe_coeff _) (fun m hm => ?_) n hn
    rw [PowerSeries.coeff_coe, if_pos hm]
  operForm := Set.univ

/-- The trivial `𝔾_m`-bundle on the formal disc `D_x = Spec ℚ[[t]]`: frames `𝔾_m(ℚ[[t]])`, acted
on by right multiplication. For the torus `𝔾_m` (`ρ = 0`) this is the oper bundle `P^Op`.
Catalogue: rt-con-twisted-affine-grassmannian. -/
abbrev torsor : DiscTorsor ℚ (LaurentPolynomial ℚ) ℚ := trivialDiscTorsor

/-- The residue `λ = 1/2` of the connection `d + λ dt/t`. -/
def residue : LaurentSeries ℚ := HahnSeries.single 0 (1 / 2 : ℚ)

/-- The regular-singular connection `d + (1/2) dt/t` on the trivial `𝔾_m`-bundle over `D_x^×`,
of standard oper form (for the torus every frame is a `B`-frame): its form in the frame `φ` is
`φ⁻¹ · (1/2) = 1/2 + θφ/φ`.
Catalogue: rt-con-twisted-affine-grassmannian. -/
def oper : OperConnection torsor gaugeData Set.univ where
  form φ := (ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ φ)⁻¹ • residue
  form_smul φ g := by
    change (ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ (φ * g))⁻¹ • residue =
      (ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ g)⁻¹ •
        (ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ φ)⁻¹ • residue
    rw [map_mul, mul_inv_rev, mul_smul]
  form_mem_operForm _ _ := Set.mem_univ _

/-- In the frame `1` the form of `oper` is `1/2`, which is not regular: the connection
`d + (1/2) dt/t` has a genuine pole. -/
theorem oper_form_one_not_regular :
    oper.form (1 : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) ∉ gaugeData.regular := by
  intro h
  have h0 : (oper.form (1 : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ)).coeff 0 = 0 := h 0 le_rfl
  change ((ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ 1)⁻¹ • residue).coeff 0 = 0 at h0
  rw [map_one, inv_one, one_smul, residue, HahnSeries.coeff_single_same] at h0
  norm_num at h0

end GmModel

end AlgebraicGeometry.AffineGrassmannian

end
