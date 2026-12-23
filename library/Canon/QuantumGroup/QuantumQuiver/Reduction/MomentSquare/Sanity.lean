/-
Tests for quantum Frobenius on functions and for the Frobenius moment maps of quivers.
-/
import Canon.Lemmas.Supplements.QuantumQuiver.ArrowExchange
import Canon.Lemmas.Supplements.QuantumQuiver.FrobeniusSemiInvariants
import Canon.Lemmas.Supplements.QuantumQuiver.PowerDeterminant
import Canon.Lemmas.Supplements.QuantumQuiver.ReflectionCommutative
import Canon.Lemmas.Supplements.QuantumQuiver.ReflectionRankTwo
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding.Sanity
import Canon.QuantumGroup.QuantumQuiver.HamiltonianLocus.Sanity
import Canon.QuantumGroup.QuantumQuiver.Reduction.MomentSquare
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CoordinateRing
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionLastRow
import Canon.Lemmas.ShortProofs.QuiverFinite.OverFrobenius
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentIdeal
import Canon.Lemmas.ShortProofs.QuiverMoment.ReflectionProduct
import Canon.Lemmas.ShortProofs.QuiverReduction.MomentChart
import Canon.Lemmas.ShortProofs.QuiverReduction.MomentSquare
import Canon.Lemmas.ShortProofs.QuiverReductionTests.ArrowInversion

/-!
# Tests for the square of the moment maps

Quantum Frobenius embeds `O(GL_N)` in the centre of the reflection equation algebra and respects
products of matrices.  It takes the coordinates off the diagonal and in the last row to the `ℓ`-th
powers of the generators, and the determinant to that of the quantum determinant.

For every quiver there is an equivariant central embedding of `O(M_fr(Q, d)°)` that makes the square
commute, as in Theorem 5.31.  A map that does so is determined on the entries of the classical
moment map; when all vertices are lines it is asked to take them to `ℓ`-th powers.  For a loop on a
line the square asks nothing, both moment maps having the value one after `ℓ`-th powers.

Neither part implies the other.  For an arrow between lines the embedding after an equivariant
automorphism that inverts the moment map does not make the square commute, and the embedding after
the exchange of the arrow with its reverse makes it commute but is not equivariant.
-/

noncomputable section

namespace QuantumGroup.MomentSquareSanity

open Module.GeneralLinearBasis SourceTargetQuiver QuiverFrobenius FurtherNotions.QuantumQuiver
open ShortProofs.QuiverReduction ShortProofs.QuiverReductionTests

section Frobenius

variable {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) {N : ℕ}

/-- The values on the coordinate matrix. -/
theorem frobenius_gen : (glGen N).map (reflectionFrobenius hℓ hℓ1 hq N) =
    reflectionCoeff q N ℓ :=
  (isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq N).eq_reflectionCoeff hℓ1

/-- The functions on `GL_N` are central in the reflection equation algebra. -/
theorem frobenius_central (x : CoordRing ℂ N) (a : ReflectionAlgebra q N) :
    reflectionFrobenius hℓ hℓ1 hq N x * a = a * reflectionFrobenius hℓ hℓ1 hq N x :=
  (Subalgebra.mem_center_iff.1 (reflectionFrobenius_mem_center x) a).symm

/-- Quantum Frobenius is injective: a loop embeds `O(GL_N)` in the functions on `M_fr(Q, d)`, and
there it is the Frobenius embedding. -/
theorem frobenius_injective : Function.Injective (reflectionFrobenius hℓ hℓ1 hq N) := by
  obtain ⟨f, hf⟩ := exists_loopHom (q := q) (ℓ := ℓ) (Q := oneLoop) (d := fun _ => N) (.inl 0) rfl
  let F := frobeniusEmbedding oneLoop (fun _ => N) hℓ hℓ1 hq
  have hG := (ShortProofs.QuiverFinite.isUnit_framedFactors (Q := oneLoop) (d := fun _ => N) 0).1
  rw [sourceFactor, dif_pos (Subsingleton.elim (α := Fin 1) _ _)] at hG
  obtain ⟨e, he⟩ := exists_map_glGen hG
  let M : oneLoop.MatrixFamily (fun _ => N) (CoordRing ℂ N) := fun x =>
    Sum.rec (fun _ => glGen N) (fun _ => 1) x
  let r := FurtherTheory.QuiverAzumaya.framedHom M
    (fun e => by
      rw [sourceFactor, dif_pos (Subsingleton.elim (α := Fin 1) _ _)]
      exact (points ℂ N _ (AlgHom.id ℂ (CoordRing ℂ N))).isUnit)
    fun e => by
      rw [targetFactor, dif_pos (Subsingleton.elim (α := Fin 1) _ _)]
      exact isUnit_one
  have hg : ∀ i j, e (glGen N i j) = FramedCoordinateRing.gen ℂ oneLoop (fun _ => N) (.inl 0) i j :=
    fun i j => congrFun (congrFun he i) j
  have h₁ : F.comp e = f.comp (reflectionFrobenius hℓ hℓ1 hq N) := by
    refine algHom_ext_glGen (Matrix.ext fun i j => ?_)
    refine (congrArg F (hg i j)).trans ((frobeniusEmbedding_gen hℓ hℓ1 hq (Q := oneLoop)
      (d := fun _ => N) (.inl 0) i j).trans ((hf i j).2.symm.trans (congrArg f ?_)))
    exact (congrFun (congrFun (frobenius_gen hℓ hℓ1 hq) i) j).symm
  have h₂ : r.comp e = AlgHom.id ℂ _ := algHom_ext_glGen <| Matrix.ext fun i j =>
    (congrArg r (hg i j)).trans (FurtherTheory.QuiverAzumaya.framedHom_gen M _ _ (.inl 0) i j)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h₃ : F (e x) = 0 := (DFunLike.congr_fun h₁ x).trans ((congrArg f hx).trans (map_zero f))
  rw [← map_zero F] at h₃
  rw [← AlgHom.id_apply (R := ℂ) x, ← h₂, AlgHom.comp_apply,
    FrobeniusEmbeddingSanity.injective hℓ hℓ1 hq h₃, map_zero]

/-- It takes the coordinates in the last row to the `ℓ`-th powers of the generators. -/
theorem frobenius_last (j : Fin (N + 1)) :
    reflectionFrobenius hℓ hℓ1 hq (N + 1) (Ideal.Quotient.mk _ (.X (false, Fin.last N, j))) =
      reflGen q (N + 1) (Fin.last N) j ^ ℓ :=
  (congrFun (congrFun (frobenius_gen hℓ hℓ1 hq) _) j).trans
    (reflectionCoeff_last hq hℓ hℓ1 Fin.le_last j)

/-- It is a map of bialgebras: at the product of two reflection matrices that are exchanged by the
`R`-matrix its value is the product of the values. -/
theorem frobenius_mul {B : Type*} [Ring B] [Algebra ℂ B] (f f' g : ReflectionAlgebra q N →ₐ[ℂ] B)
    (hx : rMat q N * legTwo N ((reflGen q N).map f') * rMat q⁻¹ N *
        legOne ((reflGen q N).map f) N =
      legOne ((reflGen q N).map f) N *
        (rMat q N * legTwo N ((reflGen q N).map f') * rMat q⁻¹ N))
    (hg : (reflGen q N).map g = (reflGen q N).map f' * (reflGen q N).map f) :
    (glGen N).map (g.comp (reflectionFrobenius hℓ hℓ1 hq N)) =
      (glGen N).map (f'.comp (reflectionFrobenius hℓ hℓ1 hq N)) *
        (glGen N).map (f.comp (reflectionFrobenius hℓ hℓ1 hq N)) := by
  have e := ShortProofs.QuiverMoment.map_reflectionCoeff_mul hq hℓ hℓ1 f f' g hx hg
  rw [← frobenius_gen hℓ hℓ1 hq] at e
  exact e

end Frobenius

section Square

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- **Every quiver has such an embedding**: quantum Frobenius is equivariant and makes the square
commute. -/
theorem exists_embedding [Fintype Q.I₀] :
    ∃ (φ : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d)
      (hφ : ∀ z a, φ z * a = a * φ z) (hi : Function.Injective φ),
      IntertwinesMomentMaps hℓ hℓ1 hq hφ hi :=
  ⟨_, _, _, Supplements.intertwinesMomentMaps_locusFrobenius hℓ hℓ1 hq⟩

section Embedding

variable {φ ψ : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
  (hφ : ∀ z a, φ z * a = a * φ z) (hi : Function.Injective φ) (hψ : ∀ z a, ψ z * a = a * ψ z)
  (hj : Function.Injective ψ)

/-- Two embeddings that make the square commute agree on the entries of the classical moment
map. -/
theorem eq_on_momentMap (h : IntertwinesMomentMaps hℓ hℓ1 hq hφ hi)
    (h' : IntertwinesMomentMaps hℓ hℓ1 hq hψ hj) (v : Q.I₀) (i j) :
    φ (FramedLocusRing.momentMap ℂ Q d v i j) = ψ (FramedLocusRing.momentMap ℂ Q d v i j) := by
  obtain ⟨μ, f, hμ, hf, e⟩ := h.2 v
  obtain ⟨ν, g, hν, hg, e'⟩ := h'.2 v
  have hfg : f = g := reflectionAlgHom_ext fun a b => by
    rw [← Matrix.map_apply (f := f), hf, ← hg, Matrix.map_apply]
  have hμν : μ = ν := algHom_ext_glGen (hμ.trans hν.symm)
  rw [← hμ, Matrix.map_apply]
  subst hfg hμν
  exact DFunLike.congr_fun (e.symm.trans e') _

end Embedding

/-- When all vertices are lines the classical moment map goes to the `ℓ`-th power of the quantum
one, and this is what the square says. -/
theorem lines_iff {φ : FramedLocusRing ℂ Q (fun _ => 1) →ₐ[ℂ]
      DetLocalizedQuantumQuiverAlgebra q Q (fun _ => 1)} :
    (∀ hφ hi, IntertwinesMomentMaps (φ := φ) hℓ hℓ1 hq hφ hi → ∀ v,
      φ (FramedLocusRing.momentMap ℂ Q (fun _ => 1) v 0 0) =
        DetLocalizedQuantumQuiverAlgebra.momentMap q Q (fun _ => 1) v 0 0 ^ ℓ) ∧
    ∀ v, Supplements.IsMomentSquare hℓ hℓ1 hq φ v ↔
      φ (FramedLocusRing.momentMap ℂ Q (fun _ => 1) v 0 0) =
        DetLocalizedQuantumQuiverAlgebra.momentMap q Q (fun _ => 1) v 0 0 ^ ℓ := by
  suffices H : ∀ v, Supplements.IsMomentSquare hℓ hℓ1 hq φ v ↔ _ from
    ⟨fun _ _ h v => (H v).1 (h.2 v), H⟩
  intro v
  have hF : reflectionFrobenius hℓ hℓ1 hq 1 (glGen 1 0 0) = reflGen q 1 0 0 ^ ℓ :=
    frobenius_last hℓ hℓ1 hq 0
  refine ⟨fun ⟨μ, μq, h, h', e⟩ => ?_, fun h => ?_⟩
  · have e₀ := (DFunLike.congr_fun e (glGen 1 0 0)).symm.trans (congrArg μq hF)
    rw [← h, ← h', Matrix.map_apply, Matrix.map_apply, ← map_pow]
    exact e₀
  · obtain ⟨μ, hμ⟩ := exists_map_glGen (FramedLocusRing.isUnit_momentMap (d := fun _ => 1) v)
    obtain ⟨μq, h', -⟩ := ShortProofs.QuiverMoment.exists_momentHom_frobeniusEmbedding
      (Q := Q) (d := fun _ => 1) hℓ hℓ1 hq v
    refine ⟨μ, μq, hμ, h', algHom_ext_glGen (Matrix.ext fun i j => ?_)⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [← hμ, ← h', Matrix.map_apply, Matrix.map_apply, ← map_pow, ← hF] at h
    exact h.symm

omit [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] in
/-- For a loop on a line only equivariance is asked: every homomorphism makes the square commute. -/
theorem loop_iff {φ : FramedLocusRing ℂ oneLoop (fun _ => 1) →ₐ[ℂ]
      DetLocalizedQuantumQuiverAlgebra q oneLoop (fun _ => 1)} (hφ : ∀ z a, φ z * a = a * φ z)
    (hi : Function.Injective φ) :
    IntertwinesMomentMaps hℓ hℓ1 hq hφ hi ↔
      IsFrobeniusEquivariant (FramedLocusRing.action oneLoop fun _ => 1)
        (DetLocalizedQuantumQuiverAlgebra.action oneLoop (fun _ => 1) q) φ := by
  refine and_iff_left fun v => ((lines_iff (Q := oneLoop) hℓ hℓ1 hq).2 v).2 ?_
  obtain rfl : v = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ v 0
  have h : FramedLocusRing.momentMap ℂ oneLoop (fun _ => 1) (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) =
      1 := by
    have := HamiltonianLocusSanity.prod_det_momentMap (k := ℂ) (Q := oneLoop) (d := fun _ => 1)
    rw [← this]
    exact ((Fin.prod_univ_one _).trans (Matrix.det_fin_one _)).symm
  refine (congrArg φ h).trans ?_
  rw [map_one, MomentMapSanity.loop_value]
  simp [smul_pow]
  rw [← pow_mul, mul_comm 2 ℓ, pow_mul, hq.pow_eq_one, one_pow, one_smul]

omit [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] in
/-- **Not every equivariant central embedding makes the square commute.**  For an arrow between
lines the equivariant involution `(x, y) ↦ (x, -y / (1 + x y))` inverts the moment map, so the
embedding after it does not. -/
theorem exists_not_intertwines :
    ∃ (φ : FramedLocusRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ]
        DetLocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 1))
      (hφ : ∀ z a, φ z * a = a * φ z) (hi : Function.Injective φ),
      IsFrobeniusEquivariant (FramedLocusRing.action oneArrow fun _ => 1)
        (DetLocalizedQuantumQuiverAlgebra.action oneArrow (fun _ => 1) q) φ ∧
      ¬ IntertwinesMomentMaps hℓ hℓ1 hq hφ hi := by
  obtain ⟨φ, hφ, hi, h⟩ := exists_embedding (Q := oneArrow) (d := fun _ => 1) hℓ hℓ1 hq
  refine ⟨φ.comp locusTwist, fun z a => hφ (locusTwist z) a,
    hi.comp (Function.LeftInverse.injective locusTwist_locusTwist),
    h.1.comp _ locusTwist_equivariant, fun h' => ?_⟩
  have e := eq_on_momentMap hℓ hℓ1 hq _ _ _ _ h' h (0 : Fin 2) (0 : Fin 1) (0 : Fin 1)
  exact arrowMomentMap_ne ((hi e).symm.trans Supplements.locusTwist_arrowMomentMap)

omit [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] in
/-- **Not every central embedding that makes the square commute is equivariant.**  For an arrow
between lines the exchange of `x` and `y` fixes the moment map, but it inverts the weights. -/
theorem exists_not_equivariant :
    ∃ (φ : FramedLocusRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ]
        DetLocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 1))
      (hφ : ∀ z a, φ z * a = a * φ z) (hi : Function.Injective φ),
      (∀ v, Supplements.IsMomentSquare hℓ hℓ1 hq φ v) ∧
        ¬ IntertwinesMomentMaps hℓ hℓ1 hq hφ hi := by
  let φ := Supplements.locusFrobenius oneArrow (fun _ => 1) hℓ hℓ1 hq
  have h := Supplements.intertwinesMomentMaps_locusFrobenius
    (Q := oneArrow) (d := fun _ => 1) hℓ hℓ1 hq
  have hi := Supplements.locusFrobenius_injective (Q := oneArrow) (d := fun _ => 1) hℓ hℓ1 hq
  obtain ⟨τ, hτ, hy, hm⟩ := Supplements.exists_arrow_exchange
  refine ⟨φ.comp τ, fun z a => Supplements.locusFrobenius_comm hℓ hℓ1 hq (τ z) a, hi.comp hτ,
    fun v => ((lines_iff (Q := oneArrow) hℓ hℓ1 hq).2 v).2 ((congrArg φ (hm v)).trans
      ((lines_iff (Q := oneArrow) hℓ hℓ1 hq).1 _ _ h v)), fun h' => ?_⟩
  have hx : φ (arrowGen (.inl 0)) = ((q : ℂ) - ↑q⁻¹) ^ ℓ •
      DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) (0 : Fin 1)
        (0 : Fin 1) ^ ℓ := congrFun (congrFun ((Supplements.isLocusFrobenius_locusFrobenius
      (Q := oneArrow) (d := fun _ => 1) hℓ hℓ1 hq (0 : Fin 1)).1 (by simp)).1 (0 : Fin 1)) 0
  have h₀ := Supplements.eq_zero_of_isFrobeniusEquivariant hℓ hℓ1 hq
    (isNaturalAction_locusAction (Q := oneArrow) (d := fun _ => 1))
    (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action oneArrow (fun _ => 1) q) h'.1
    ((congrArg φ hy).trans hx)
  have hx₀ : arrowGen (.inl 0) = 0 := hi (((congrArg φ hy).symm.trans h₀).trans (map_zero φ).symm)
  refine arrowMomentMap_ne ?_
  have e := arrowMomentMap_mul
  rw [arrowMomentMap_zero, hx₀, mul_zero, add_zero] at e ⊢
  exact ((mul_one _).symm.trans e).symm

end Square

end QuantumGroup.MomentSquareSanity

namespace Supplements.MomentSquareSanity

open QuantumGroup Module.GeneralLinearBasis QuiverFrobenius Matrix
open scoped Kronecker

variable {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) {N : ℕ}

/-- Coordinates off the diagonal go to the `ℓ`-th powers of the generators. -/
theorem reflectionFrobenius_of_ne {i j : Fin N} (h : i ≠ j) :
    reflectionFrobenius hℓ hℓ1 hq N (glGen N i j) = reflGen q N i j ^ ℓ :=
  (congrFun (congrFun (QuantumGroup.MomentSquareSanity.frobenius_gen hℓ hℓ1 hq) i) j).trans
    (reflectionCoeff_eq_pow hq hℓ hℓ1 (.inl h.symm))

/-- The determinant goes to the `ℓ`-th power of the quantum determinant. -/
theorem reflectionFrobenius_det :
    reflectionFrobenius hℓ hℓ1 hq N (glGen N).det = reflectionQDet q (reflGen q N) ^ ℓ :=
  det_reflectionCoeff hℓ hℓ1 hq (reflectionFrobenius hℓ hℓ1 hq N).toRingHom
    (QuantumGroup.MomentSquareSanity.frobenius_gen hℓ hℓ1 hq)

section ReflectionEquationAlgebra

/-- The homomorphisms out of `O_q(GL_N)` are the invertible solutions of the reflection equation
`R₂₁ A₁ R A₂ = A₂ R₂₁ A₁ R`, and on `O(GL_N)` they give the `ℓ`-th powers off the diagonal. -/
theorem exists_hom_iff {B : Type*} [Ring B] [Algebra ℂ B] (A : (Matrix (Fin N) (Fin N) B)ˣ) :
    let R : Matrix (Fin N × Fin N) (Fin N × Fin N) B := (glRMatrix q N).map (algebraMap ℂ B)
    let R₂₁ := R.submatrix Prod.swap Prod.swap
    let A₁ := A.val ⊗ₖ (1 : Matrix (Fin N) (Fin N) B)
    let A₂ := (1 : Matrix (Fin N) (Fin N) B) ⊗ₖ A.val
    (∃ f : ReflectionAlgebra q N →ₐ[ℂ] B, (reflGen q N).map f = A.val ∧
        (∀ g : ReflectionAlgebra q N →ₐ[ℂ] B, (reflGen q N).map g = A.val → g = f) ∧
        ∀ i j, i ≠ j → f (reflectionFrobenius hℓ hℓ1 hq N (glGen N i j)) = A.val i j ^ ℓ) ↔
      R₂₁ * A₁ * R * A₂ = A₂ * R₂₁ * A₁ * R := by
  change _ ↔ IsReflection q A.val
  refine ⟨fun ⟨f, hf, _⟩ => hf ▸ (isReflection_reflGen (N := N) q).1.map q f, fun h => ?_⟩
  have hf : (reflGen q N).map (reflectionLift A.val A.inv h A.val_inv A.inv_val) = A.val :=
    Matrix.ext fun i j => reflectionLift_gen _ _ _ i j
  refine ⟨reflectionLift A.val A.inv h A.val_inv A.inv_val, hf, fun g hg =>
    reflectionAlgHom_ext fun i j => congrFun (congrFun (hg.trans hf.symm) i) j, fun i j hij => ?_⟩
  rw [reflectionFrobenius_of_ne hℓ hℓ1 hq hij, map_pow]
  exact congrArg (· ^ ℓ) (congrFun (congrFun hf i) j)

/-- The six relations of `O_q(GL_2)` between the entries of its matrix, and the values of quantum
Frobenius: all coordinates but the first go to `ℓ`-th powers, the first is given by the
determinant. -/
theorem relations_two :
    let i := reflectionFrobenius hℓ hℓ1 hq 2
    let a := reflGen q 2 0 0
    let b := reflGen q 2 0 1
    let c := reflGen q 2 1 0
    let d := reflGen q 2 1 1
    (a * d = d * a ∧ d * b = (q : ℂ) ^ 2 • (b * d) ∧ c * d = (q : ℂ) ^ 2 • (d * c) ∧
      (q : ℂ) • (b * a - a * b) = ((q : ℂ) - ↑q⁻¹) • (b * d) ∧
      (q : ℂ) • (a * c - c * a) = ((q : ℂ) - ↑q⁻¹) • (d * c) ∧
      (q : ℂ) • (b * c - c * b) = ((q : ℂ) - ↑q⁻¹) • (d * d - d * a)) ∧
    i (glGen 2 0 1) = b ^ ℓ ∧ i (glGen 2 1 0) = c ^ ℓ ∧ i (glGen 2 1 1) = d ^ ℓ ∧
      i (glGen 2 0 0) * d ^ ℓ = b ^ ℓ * c ^ ℓ + reflectionQDet q (reflGen q 2) ^ ℓ := by
  intro i a b c d
  obtain ⟨h₁, h₂, h₃, h⟩ := (isReflection_two_iff _).1 (isReflection_reflGen (N := 2) q).1
  have hb : i (glGen 2 0 1) = b ^ ℓ := reflectionFrobenius_of_ne hℓ hℓ1 hq (by decide)
  have hc : i (glGen 2 1 0) = c ^ ℓ := reflectionFrobenius_of_ne hℓ hℓ1 hq (by decide)
  have hd : i (glGen 2 1 1) = d ^ ℓ := QuantumGroup.MomentSquareSanity.frobenius_last hℓ hℓ1 hq 1
  refine ⟨⟨h₃, h₁, h₂, h⟩, hb, hc, hd, ?_⟩
  rw [← hb, ← hc, ← hd, ← reflectionFrobenius_det hℓ hℓ1 hq, Matrix.det_fin_two, ← map_mul,
    ← map_mul]
  exact (congrArg i (by ring)).trans (map_add i _ _)

/-- For `q = 1` the reflection equation algebra is the algebra of functions on `GL_N`.  At a root of
unity it is not commutative for `N = 2`, so that quantum Frobenius is not surjective. -/
theorem classical_and_quantum :
    (∃ e : CoordRing ℂ N ≃ₐ[ℂ] ReflectionAlgebra (1 : ℂˣ) N, (glGen N).map e = reflGen 1 N) ∧
      ¬ Function.Surjective (reflectionFrobenius hℓ hℓ1 hq 2) := by
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨e, he⟩ := exists_coordRing_equiv_reflectionAlgebra ℂ N
    exact ⟨e, Matrix.ext he⟩
  · obtain ⟨x, hx⟩ := h (reflGen q 2 0 1)
    refine not_commute_reflGen (q := q) (hq.pow_ne_one_of_pos_of_lt two_ne_zero ?_)
      (hx ▸ QuantumGroup.MomentSquareSanity.frobenius_central hℓ hℓ1 hq x _)
    obtain ⟨k, rfl⟩ := hℓ
    omega

end ReflectionEquationAlgebra

section Plane

variable {B : Type*} [Ring B] [Algebra ℂ B] {z : Matrix (Fin 1) (Fin N) B}
  (f : ReflectionAlgebra q N →ₐ[ℂ] B)

/-- `O_q(GL_N)` coacts on the quantum plane by `z ↦ z A`, and quantum Frobenius gives the coaction
on the `ℓ`-th powers.  The braiding and its inverse give the same. -/
theorem row_mul_pow (hz : IsPlane q z) {σ : Bool} (hc : IsCross q σ z ((reflGen q N).map f)) :
    IsPlane q (z * (reflGen q N).map f) ∧ ∀ j, (z * (reflGen q N).map f) 0 j ^ ℓ =
      ∑ k, z 0 k ^ ℓ * f (reflectionFrobenius hℓ hℓ1 hq N (glGen N k j)) := by
  have hA : IsReflection q ((reflGen q N).map f) := (isReflection_reflGen (N := N) q).1.map q f
  refine ⟨?_, fun j => (QuiverFrobenius.row_mul_pow hq hℓ hℓ1 hz f hc j).trans ?_⟩
  · cases σ
    exacts [hc.isPlane_mul hz hA, ShortProofs.QuiverMoment.isPlane_mul_of_cross_true hz hA hc]
  · rw [← QuantumGroup.MomentSquareSanity.frobenius_gen hℓ hℓ1 hq]
    rfl

end Plane

/-- For `N = 1` a coordinate `z` and the generator `a` are crossed by `a z = q² z a`, and then
`(z a)^ℓ = z^ℓ i(x)`. -/
theorem line_cross {B : Type*} [Ring B] [Algebra ℂ B] (z : Matrix (Fin 1) (Fin 1) B)
    (f : ReflectionAlgebra q 1 →ₐ[ℂ] B) :
    let a := f (reflGen q 1 0 0)
    (IsCross q false z ((reflGen q 1).map f) ↔ a * z 0 0 = (q : ℂ) ^ 2 • (z 0 0 * a)) ∧
      (a * z 0 0 = (q : ℂ) ^ 2 • (z 0 0 * a) →
        (z 0 0 * a) ^ ℓ = z 0 0 ^ ℓ * f (reflectionFrobenius hℓ hℓ1 hq 1 (glGen 1 0 0))) := by
  intro a
  have H : IsCross q false z ((reflGen q 1).map f) ↔ a * z 0 0 = (q : ℂ) ^ 2 • (z 0 0 * a) := by
    unfold IsCross
    rw [← Matrix.ext_iff]
    simp only [Prod.forall, Fin.forall_fin_one]
    simp [a, Matrix.mul_apply, Fintype.sum_prod_type, glRMatrix, crossR, glR21,
      Algebra.algebraMap_eq_smul_one, smul_smul, pow_two]
  refine ⟨H, fun h => ?_⟩
  have e := (row_mul_pow hℓ hℓ1 hq f (z := z) (fun j l hjl => absurd hjl (by omega)) (H.2 h)).2 0
  simpa [Matrix.mul_apply, a] using e

/-- Quantum Frobenius is the only homomorphism that gives the coaction on the `ℓ`-th powers of a
quantum plane. -/
theorem isPowerCoaction_iff {i : CoordRing ℂ N →ₐ[ℂ] ReflectionAlgebra q N} :
    IsPowerCoaction q ℓ i ↔ i = reflectionFrobenius hℓ hℓ1 hq N := by
  have h := existsUnique_reflectionFrobenius hℓ hℓ1 hq N
  exact ⟨fun hi => h.unique hi h.choose_spec.1, fun hi => hi ▸ h.choose_spec.1⟩

/-- Quantum Frobenius gives the coaction on the `ℓ`-th powers and embeds `O(GL_N)` in the centre. -/
theorem isPowerCoaction_reflectionFrobenius :
    IsPowerCoaction q ℓ (reflectionFrobenius hℓ hℓ1 hq N) ∧
      Function.Injective (reflectionFrobenius hℓ hℓ1 hq N) ∧
        ∀ x a, Commute (reflectionFrobenius hℓ hℓ1 hq N x) a :=
  ⟨(isPowerCoaction_iff hℓ hℓ1 hq).2 rfl,
    QuantumGroup.MomentSquareSanity.frobenius_injective hℓ hℓ1 hq,
    QuantumGroup.MomentSquareSanity.frobenius_central hℓ hℓ1 hq⟩

/-- On `O(GL_1)`, the Laurent polynomials, quantum Frobenius is `T ↦ T^ℓ`. -/
theorem exists_laurent_equiv :
    ∃ e : ReflectionAlgebra q 1 ≃ₐ[ℂ] LaurentPolynomial ℂ,
      e (reflGen q 1 0 0) = LaurentPolynomial.T 1 ∧
        e (reflectionFrobenius hℓ hℓ1 hq 1 (glGen 1 0 0)) = LaurentPolynomial.T ℓ := by
  obtain ⟨e, he⟩ := exists_reflectionAlgebra_equiv_laurentPolynomial q
  have h : reflectionFrobenius hℓ hℓ1 hq 1 (glGen 1 0 0) = reflGen q 1 0 0 ^ ℓ :=
    QuantumGroup.MomentSquareSanity.frobenius_last hℓ hℓ1 hq 0
  exact ⟨e, he, by rw [h, map_pow, he, LaurentPolynomial.T_pow, mul_one]⟩

/-- For `N = 2` the values are not the `ℓ`-th powers of all generators. -/
theorem map_glGen_ne : (glGen 2).map (reflectionFrobenius hℓ hℓ1 hq 2) ≠
    (reflGen q 2).map (· ^ ℓ) := fun h =>
  not_isPowerMatrix_map_pow hℓ hℓ1 hq (h ▸ isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq 2)

end Supplements.MomentSquareSanity

end
