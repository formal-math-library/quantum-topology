/-
Tests for quantum Frobenius on the functions of the open locus of a quiver.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.LoopLarge
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.MatrixFibres
import Canon.Lemmas.Supplements.QuantumQuiver.FrobeniusSemiInvariants
import Canon.Lemmas.Supplements.QuantumQuiver.PowerDeterminant
import Canon.Lemmas.ShortProofs.QuiverFinite.OverFrobenius
import Canon.Lemmas.ShortProofs.QuiverReductionTests.ArrowInversion
import Canon.QuantumGroup.QuantumQuiver.MomentMap.Sanity
import Canon.QuantumGroup.QuantumQuiver.Reduction.LocusFrobenius

/-!
# Tests for quantum Frobenius on `O(M_fr(Q, d)°)`

For every quiver quantum Frobenius is a central embedding, equivariant for the quantum group of
`GL_d`, for which the square of the two moment maps commutes, and it is the only homomorphism with
its values.  It is the quantum Frobenius embedding of the functions of the classical varieties of
the edge algebras after a chart that respects the moment maps.  Its image has the `ℓ`-th powers of
the generators of arrows between different vertices.  If there are no loops, it is the whole centre,
and the algebra is a finite module over it.

For an arrow between lines the values are computed, and no multiples of `x^ℓ` and `∂^ℓ` as values
of `x` and `y` make the square commute.  For a loop they are the `ℓ`-th powers of the generators off
the diagonal, and that of the quantum determinant.
-/

noncomputable section

namespace Supplements.LocusFrobeniusSanity

open QuantumGroup SourceTargetQuiver QuiverFrobenius QuantumGroup.MomentMapSanity
open ShortProofs.QuiverReduction

variable {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

section Properties

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ}

/-- Quantum Frobenius is the only homomorphism with its values. -/
theorem isLocusFrobenius_iff
    {φ : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d} :
    IsLocusFrobenius hℓ hℓ1 hq φ ↔ φ = locusFrobenius Q d hℓ hℓ1 hq :=
  ⟨fun h => h.eq (isLocusFrobenius_locusFrobenius hℓ hℓ1 hq),
    fun h => h ▸ isLocusFrobenius_locusFrobenius hℓ hℓ1 hq⟩

/-- **It is a central embedding with the properties of Theorem 5.31**: it is equivariant and makes
the square of the two moment maps commute. -/
theorem exists_intertwinesMomentMaps [Fintype Q.I₀] :
    ∃ (hc : ∀ z a, locusFrobenius Q d hℓ hℓ1 hq z * a = a * locusFrobenius Q d hℓ hℓ1 hq z)
      (hi : Function.Injective (locusFrobenius Q d hℓ hℓ1 hq)),
      IntertwinesMomentMaps hℓ hℓ1 hq hc hi :=
  ⟨_, _, intertwinesMomentMaps_locusFrobenius hℓ hℓ1 hq⟩

/-- It is the quantum Frobenius embedding of the functions of the classical varieties of the edge
algebras, after an equivariant chart that respects the moment maps. -/
theorem exists_chart {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀]
    [Fintype Q.I₁] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} :
    ∃ χ : FramedLocusRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d,
      (∀ v h z, χ (((FramedLocusRing.action Q d).atVertex v).act h z) =
        ((FramedCoordinateRing.action Q d).atVertex v).act h (χ z)) ∧
      (∀ v, (FramedLocusRing.momentMap ℂ Q d v).map χ = FramedCoordinateRing.momentMap ℂ Q d v) ∧
      locusFrobenius Q d hℓ hℓ1 hq = (frobeniusEmbedding Q d hℓ hℓ1 hq).comp χ :=
  ⟨_, isMomentChart_momentChart.equivariant, isMomentChart_momentChart.momentMap,
    locusFrobenius_eq hℓ hℓ1 hq⟩

/-- The `ℓ`-th powers of the generators of an arrow between different vertices lie in its image. -/
theorem pow_mem_range {x : Q.I₁ ⊕ Q.I₁} (hx : Q.doubledSource x ≠ Q.doubledTarget x) (i j) :
    DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j ^ ℓ ∈
      (locusFrobenius Q d hℓ hℓ1 hq).range := by
  rcases x with e | e
  · let a := DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e) i j
    have h : _ = ((q : ℂ) - ↑q⁻¹) ^ ℓ • a ^ ℓ :=
      congrFun (congrFun ((isLocusFrobenius_locusFrobenius hℓ hℓ1 hq e).1 hx).1 i) j
    rw [← inv_smul_smul₀ (pow_ne_zero ℓ (sub_inv_ne_zero_of_odd hℓ hℓ1 hq)) (a ^ ℓ), ← h]
    exact Subalgebra.smul_mem _ (AlgHom.mem_range_self _ _) _
  · exact ⟨_, congrFun (congrFun ((isLocusFrobenius_locusFrobenius (Q := Q) (d := d)
      hℓ hℓ1 hq e).1 hx.symm).2 i) j⟩

end Properties

/-- **It is equivariant**: the quantum group acts on the image through quantum Frobenius. -/
theorem isFrobeniusEquivariant {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀]
    [Fintype Q.I₁] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} :
    IsFrobeniusEquivariant (FramedLocusRing.action Q d)
      (DetLocalizedQuantumQuiverAlgebra.action Q d q) (locusFrobenius Q d hℓ hℓ1 hq) :=
  isFrobeniusEquivariant_locusFrobenius hℓ hℓ1 hq

/-- For a quiver without loops the chart is onto. -/
theorem surjective_momentChart {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀]
    [Fintype Q.I₁] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} (hQ : ∀ e, Q.s e ≠ Q.t e) :
    Function.Surjective (ShortProofs.QuiverReduction.momentChart Q d) := fun z => by
  obtain ⟨w, n, h⟩ := (ShortProofs.QuiverReduction.isMomentChart_momentChart
    (Q := Q) (d := d)).surj z
  have h1 : ShortProofs.QuiverReduction.loopDeterminant Q d = 1 :=
    Finset.prod_eq_one fun e _ => dif_neg (hQ e)
  exact ⟨w, by rw [← h, h1, map_one, one_pow, one_mul]⟩

/-- **For a quiver without loops the image is the whole centre.** -/
theorem range_eq_center {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀]
    [Fintype Q.I₁] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} (hQ : ∀ e, Q.s e ≠ Q.t e) :
    (locusFrobenius Q d hℓ hℓ1 hq).range =
      Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) := by
  have hc := frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq
  have H := FurtherTheory.QuiverAzumaya.hasMatrixFibres_of_hasLargeModules hℓ hℓ1 hq
    (fun z a => (Subalgebra.mem_center_iff.1 (hc z) a).symm)
    (FurtherTheory.QuiverAzumaya.hasLargeModules_of_hasLargeLoops hℓ hℓ1 hq
      (fun N => FurtherTheory.QuiverAzumaya.hasLargeLoops hℓ hℓ1 hq
        (FurtherTheory.QuiverAzumaya.hasLargeEdges_of_isPrimitiveRoot hℓ hℓ1 hq N N)) Q d)
  rw [← H.range_eq_center, locusFrobenius_eq]
  exact SetLike.coe_injective ((AlgHom.coe_range _).trans (Eq.trans
    ((surjective_momentChart hQ).range_comp (frobeniusEmbedding Q d hℓ hℓ1 hq))
      (AlgHom.coe_range _).symm))

/-- **For a quiver without loops `D_q(Mat(Q, d))°` is a finite module** over `O(M_fr(Q, d)°)`. -/
theorem exists_finite_span {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀]
    [Fintype Q.I₁] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} (hQ : ∀ e, Q.s e ≠ Q.t e) :
    ∃ s : Finset (DetLocalizedQuantumQuiverAlgebra q Q d), ∀ a, ∃ c : _ → FramedLocusRing ℂ Q d,
      a = ∑ v ∈ s, locusFrobenius Q d hℓ hℓ1 hq (c v) * v := by
  have hc (z a) : frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z :=
    (Subalgebra.mem_center_iff.1 (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq z) a).symm
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  obtain ⟨s, hs⟩ := (ShortProofs.QuiverFinite.moduleFinite_frobeniusEmbedding hℓ hℓ1 hq hc).fg_top
  choose w hw using surjective_momentChart (Q := Q) (d := d) hQ
  refine ⟨s, fun a => ?_⟩
  obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 (hs ▸ Submodule.mem_top : a ∈ _)
  refine ⟨fun v => w (f v), Finset.sum_congr rfl fun v _ => ?_⟩
  rw [locusFrobenius_eq, AlgHom.comp_apply, hw]
  exact Algebra.smul_def _ _

section Arrow

/-- The coordinates of an arrow between two lines and of its reverse. -/
abbrev lineCoord (x : Fin 1 ⊕ Fin 1) : FramedLocusRing ℂ oneArrow fun _ => 1 :=
  FramedLocusRing.gen ℂ oneArrow (fun _ => 1) x (0 : Fin 1) (0 : Fin 1)

/-- The generators `x` and `∂` of the algebra of an arrow between two lines. -/
abbrev lineGen (q : ℂˣ) (x : Fin 1 ⊕ Fin 1) :
    DetLocalizedQuantumQuiverAlgebra q oneArrow fun _ => 1 :=
  DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) x (0 : Fin 1) (0 : Fin 1)

/-- For an arrow between lines `x` goes to `(q - q⁻¹)^ℓ x^ℓ`, the function `1 + x y` to the inverse
of `(1 + (q - q⁻¹) x ∂)^ℓ` and `y` to the product of this with `-∂^ℓ`. -/
theorem arrow_values :
    let φ := locusFrobenius oneArrow (fun _ => 1) hℓ hℓ1 hq
    let g := 1 + ((q : ℂ) - ↑q⁻¹) • (lineGen q (.inl 0) * lineGen q (.inr 0))
    φ (lineCoord (.inl 0)) = ((q : ℂ) - ↑q⁻¹) ^ ℓ • lineGen q (.inl 0) ^ ℓ ∧
      φ (1 + lineCoord (.inl 0) * lineCoord (.inr 0)) * g ^ ℓ = 1 ∧
        φ (lineCoord (.inr 0)) * g ^ ℓ = -lineGen q (.inr 0) ^ ℓ := by
  intro φ g
  let x := lineCoord (.inl 0)
  let y := lineCoord (.inr 0)
  let X : Matrix (Fin 1) (Fin 1) (FramedLocusRing ℂ oneArrow fun _ => 1) :=
    FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inl 0)
  let Y : Matrix (Fin 1) (Fin 1) (FramedLocusRing ℂ oneArrow fun _ => 1) :=
    FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inr 0)
  obtain ⟨h₁, h₂⟩ := (isLocusFrobenius_locusFrobenius (Q := oneArrow) (d := fun _ => 1)
    hℓ hℓ1 hq (0 : Fin 1)).1 (by simp)
  let u := (1 + X * Y)⁻¹ 0 0
  have hu : (1 + x * y) * u = 1 := by
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv (1 + X * Y)
      (isUnit_det_locus ℂ (Q := oneArrow) (fun _ => 1) 0)) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_one] at h
    exact h
  have hx : φ x = ((q : ℂ) - ↑q⁻¹) ^ ℓ • arrowX q ^ ℓ :=
    congrFun (congrFun h₁ (0 : Fin 1)) (0 : Fin 1)
  have hy : φ (-(y * u)) = arrowD q ^ ℓ := by
    refine Eq.trans (congrArg φ ?_) (congrFun (congrFun h₂ (0 : Fin 1)) (0 : Fin 1))
    change _ = (Y * -(1 + X * Y)⁻¹) 0 0
    simp [Matrix.mul_apply, y, u, Y]
  have hg : φ u = (1 + ((q : ℂ) - ↑q⁻¹) • (arrowX q * arrowD q)) ^ ℓ := by
    rw [arrow_factor_pow q hq hℓ, ← smul_mul_assoc, ← hx, ← hy, ← map_mul, ← map_one φ, ← map_add]
    exact congrArg φ (by linear_combination hu)
  refine ⟨hx, ?_, ?_⟩
  · change _ * (1 + _ • (arrowX q * arrowD q)) ^ ℓ = 1
    rw [← hg, ← map_mul]
    exact (congrArg φ hu).trans (map_one φ)
  · change _ * (1 + _ • (arrowX q * arrowD q)) ^ ℓ = -arrowD q ^ ℓ
    rw [← hg, ← hy, ← map_mul, ← map_neg, neg_neg]

/-- An embedding for which the square commutes agrees with quantum Frobenius on `1 + x y`, so that
**its values at `x` and `y` are not both multiples of the `ℓ`-th powers of `x` and `∂`**.  This is
why `-y (1 + x y)⁻¹` takes the place of `y`. -/
theorem eq_of_intertwines {φ : FramedLocusRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ]
      DetLocalizedQuantumQuiverAlgebra q oneArrow fun _ => 1} (hc : ∀ z a, φ z * a = a * φ z)
    (hi : Function.Injective φ) (h : IntertwinesMomentMaps hℓ hℓ1 hq hc hi) :
    φ (1 + lineCoord (.inl 0) * lineCoord (.inr 0)) = locusFrobenius oneArrow (fun _ => 1) hℓ hℓ1 hq
        (1 + lineCoord (.inl 0) * lineCoord (.inr 0)) ∧
      ∀ c c' : ℂ, ¬ (φ (lineCoord (.inl 0)) = c • lineGen q (.inl 0) ^ ℓ ∧
        φ (lineCoord (.inr 0)) = c' • lineGen q (.inr 0) ^ ℓ) := by
  let ψ := locusFrobenius oneArrow (fun _ => 1) hℓ hℓ1 hq
  let x := lineCoord (.inl 0)
  let y := lineCoord (.inr 0)
  obtain ⟨hψ, hj, h'⟩ := exists_intertwinesMomentMaps (Q := oneArrow) (d := fun _ => 1) hℓ hℓ1 hq
  have hm : φ (1 + x * y) = ψ (1 + x * y) := by
    obtain ⟨μ, f, hμ, hf, e⟩ := h.2 (0 : Fin 2)
    obtain ⟨ν, g, hν, hg, e'⟩ := h'.2 (0 : Fin 2)
    obtain rfl : μ = ν := algHom_ext_glGen (hμ.trans hν.symm)
    obtain rfl : f = g := reflectionAlgHom_ext fun i j =>
      congrFun (congrFun (hf.trans hg.symm) i) j
    have e₀ : μ (glGen 1 0 0) = 1 + x * y := (congrFun (congrFun hμ (0 : Fin 1)) (0 : Fin 1)).trans
      (ShortProofs.QuiverReductionTests.arrowMomentMap_zero.trans (congrArg _ (mul_comm _ _)))
    rw [← e₀]
    exact DFunLike.congr_fun (e.symm.trans e') _
  refine ⟨hm, fun c c' ⟨hx, hy⟩ => ?_⟩
  have h₂ : ψ (1 + x * y) * (1 + ((q : ℂ) - ↑q⁻¹) • (arrowX q * arrowD q)) ^ ℓ = 1 :=
    (arrow_values hℓ hℓ1 hq).2.1
  rw [arrow_factor_pow q hq hℓ] at h₂
  have hs : ((q : ℂ) - ↑q⁻¹) ^ ℓ ≠ 0 := pow_ne_zero ℓ (sub_inv_ne_zero_of_odd hℓ hℓ1 hq)
  set s := ((q : ℂ) - ↑q⁻¹) ^ ℓ
  have h₁ : ψ (1 + x * y) = 1 + (c * c') • (arrowX q ^ ℓ * arrowD q ^ ℓ) := by
    rw [← hm, map_add, map_one, map_mul, hx, hy, smul_mul_smul_comm]
    rfl
  have key : s • (x * y * (1 + x * y)) + (c * c') • (x * y) = 0 := by
    set P := arrowX q ^ ℓ * arrowD q ^ ℓ
    have hxy : ψ (x * y) = (c * c') • P := by simpa using h₁
    rw [h₁] at h₂
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, add_assoc,
      add_eq_left] at h₂
    refine hj ?_
    change ψ _ = ψ _
    rw [map_add, map_smul, map_smul, map_mul, h₁, hxy, map_zero, mul_add, mul_one,
      smul_mul_smul_comm]
    exact Eq.trans (by module) ((congrArg ((c * c') • ·) h₂).trans (smul_zero _))
  have hp : ∀ a : ℂ, 1 + a ≠ 0 → s * (a * (1 + a)) + c * c' * a = 0 := fun a ha => by
    obtain ⟨p, hp⟩ := exists_locusPoint (k := ℂ) (Q := oneArrow) (d := fun _ => 1)
      (fun z => Matrix.of fun _ _ => Sum.elim (fun _ => a) (fun _ => (1 : ℂ)) z) fun e => by
        simpa [startDeterminant, Matrix.mul_apply] using ha
    have e := congrArg p key
    have hx' : p x = a := hp (.inl 0) 0 0
    have hy' : p y = 1 := hp (.inr 0) 0 0
    simpa [hx', hy'] using e
  have e₁ := hp 1 (by norm_num)
  have e₂ := hp 2 (by norm_num)
  exact hs (by linear_combination (e₂ - 2 * e₁) / 2)

/-- **Not every equivariant central embedding is quantum Frobenius**: the equivariant involution
that inverts the moment map of the arrow gives another one. -/
theorem exists_central_embedding_ne :
    ∃ φ : FramedLocusRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ]
        DetLocalizedQuantumQuiverAlgebra q oneArrow fun _ => 1,
      (∀ z a, φ z * a = a * φ z) ∧ Function.Injective φ ∧
        IsFrobeniusEquivariant (FramedLocusRing.action oneArrow fun _ => 1)
          (DetLocalizedQuantumQuiverAlgebra.action oneArrow (fun _ => 1) q) φ ∧
        φ ≠ locusFrobenius oneArrow (fun _ => 1) hℓ hℓ1 hq := by
  obtain ⟨hc, hi, h⟩ := exists_intertwinesMomentMaps (Q := oneArrow) (d := fun _ => 1) hℓ hℓ1 hq
  refine ⟨(locusFrobenius oneArrow (fun _ => 1) hℓ hℓ1 hq).comp locusTwist,
    fun z a => hc (locusTwist z) a, hi.comp (Function.LeftInverse.injective locusTwist_locusTwist),
    h.1.comp _ locusTwist_equivariant,
    fun h => ShortProofs.QuiverReductionTests.arrowMomentMap_ne
      ((hi (DFunLike.congr_fun h _)).symm.trans locusTwist_arrowMomentMap)⟩

end Arrow

section Loop

variable (N : ℕ)

/-- The coordinate matrices of a loop and of its reverse. -/
abbrev loopCoord (x : Fin 1 ⊕ Fin 1) :
    Matrix (Fin N) (Fin N) (FramedLocusRing ℂ oneLoop fun _ => N) :=
  FramedLocusRing.gen ℂ oneLoop (fun _ => N) x

/-- The matrices of generators of the algebra of a loop. -/
abbrev loopGen (q : ℂˣ) (x : Fin 1 ⊕ Fin 1) :
    Matrix (Fin N) (Fin N) (DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => N) :=
  DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) x

/-- The values at a loop: the algebra of a loop has two copies `A`, `D` of the reflection equation
algebra, and `1 + X Y` and the inverse of `X` go to the images of `O(GL_N)` in them. -/
theorem exists_loopHoms :
    let φ := locusFrobenius oneLoop (fun _ => N) hℓ hℓ1 hq
    let C := (glGen N).map (reflectionFrobenius hℓ hℓ1 hq N)
    ∃ a b : ReflectionAlgebra q N →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => N,
      (reflGen q N).map a = loopGen N q (.inl 0) ∧ (reflGen q N).map b = loopGen N q (.inr 0) ∧
        (1 + loopCoord N (.inl 0) * loopCoord N (.inr 0)).map φ = C.map a ∧
          (loopCoord N (.inl 0)).map φ * C.map b = 1 :=
  (isLocusFrobenius_locusFrobenius (Q := oneLoop) (d := fun _ => N) hℓ hℓ1 hq (0 : Fin 1)).2 rfl

/-- At a loop the entries of `1 + X Y` off the diagonal and in the last row go to the `ℓ`-th powers
of those of `A`, and the determinant to that of the quantum determinant. -/
theorem loop_values :
    let φ := locusFrobenius oneLoop (fun _ => N) hℓ hℓ1 hq
    let U := 1 + loopCoord N (.inl 0) * loopCoord N (.inr 0)
    (∀ i j, j ≠ i ∨ (∀ m, m ≤ i) → φ (U i j) = loopGen N q (.inl 0) i j ^ ℓ) ∧
      φ U.det = reflectionQDet q (loopGen N q (.inl 0)) ^ ℓ := by
  intro φ U
  obtain ⟨a, b, ha, -, hU, -⟩ := exists_loopHoms hℓ hℓ1 hq N
  have hC := (isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq N).eq_reflectionCoeff hℓ1
  refine ⟨fun i j h => ?_, ?_⟩
  · refine (congrFun (congrFun hU i) j).trans ?_
    rw [hC, Matrix.map_apply, reflectionCoeff_eq_pow hq hℓ hℓ1 h, map_pow, ← ha, Matrix.map_apply]
  · rw [← ha, ← map_reflectionQDet, ← map_pow, ← det_reflectionCoeff hℓ hℓ1 hq
      (reflectionFrobenius hℓ hℓ1 hq N).toRingHom hC]
    refine (map_det_eq_sum φ.toRingHom U).trans (Eq.trans ?_ (map_det_eq_sum
      (a.comp (reflectionFrobenius hℓ hℓ1 hq N)).toRingHom (glGen N)).symm)
    exact congrArg (fun M : Matrix (Fin N) (Fin N) _ => ∑ σ : Equiv.Perm (Fin N),
      Equiv.Perm.sign σ • (List.ofFn fun i => M (σ i) i).prod) hU

/-- For a loop on a line `1 + x y` goes to `a^ℓ` and `x` to the inverse of `d^ℓ`. -/
theorem loop_line :
    let φ := locusFrobenius oneLoop (fun _ => 1) hℓ hℓ1 hq
    let x := loopCoord 1 (.inl 0) 0 0
    let y := loopCoord 1 (.inr 0) 0 0
    φ (1 + x * y) = loopGen 1 q (.inl 0) 0 0 ^ ℓ ∧ φ x * loopGen 1 q (.inr 0) 0 0 ^ ℓ = 1 := by
  intro φ x y
  obtain ⟨a, b, ha, hb, hU, hX⟩ := exists_loopHoms hℓ hℓ1 hq 1
  have hC : (glGen 1).map (reflectionFrobenius hℓ hℓ1 hq 1) = (reflGen q 1).map (· ^ ℓ) := by
    rw [(isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq 1).eq_reflectionCoeff hℓ1]
    exact Matrix.ext fun i j => reflectionCoeff_eq_pow hq hℓ hℓ1 (.inr fun _ => by omega)
  rw [hC] at hU hX
  have h₁ := congrFun (congrFun hU 0) 0
  have h₂ := congrFun (congrFun hX 0) 0
  rw [← ha, ← hb, Matrix.map_apply, Matrix.map_apply, ← map_pow, ← map_pow]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.add_apply] at h₁ h₂
  exact ⟨h₁, h₂⟩

end Loop

end Supplements.LocusFrobeniusSanity

end
