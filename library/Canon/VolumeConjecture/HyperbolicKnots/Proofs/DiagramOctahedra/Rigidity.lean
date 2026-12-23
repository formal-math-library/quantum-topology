import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.Uniqueness

/-!
# Representations with the volume of the knot

Two representations of the group of a hyperbolic knot by matrices, with unipotent meridians, are
conjugate if the corners of a diagram have the same value for both, which is the volume of the knot
up to sign.

## Main results

* `KashaevVolumeConjecture.DiagramOctahedra.blochWignerHom_cornerSymbol_conj`: complex conjugation
  changes the sign of a corner.
* `KashaevVolumeConjecture.DiagramOctahedra.exists_forall_eq_conj`: the two representations are
  conjugate.
-/

noncomputable section

open Diagram Hyperbolic Hyperbolic.CompleteStructure FiniteTypeFoundations Knot
open Matrix hiding trace_conj
open Jorgensen (trace_conj)
open KashaevVolumeConjecture.RepresentationVolume (eq_of_moebius_eq)
open scoped MatrixGroups OnePoint Manifold ComplexConjugate

namespace KashaevVolumeConjecture.DiagramOctahedra

/-- The complex conjugate of a matrix. -/
def conjMatrix : SL(2, ℂ) →* SL(2, ℂ) := Matrix.SpecialLinearGroup.map (starRingEnd ℂ)

/-- The complex conjugate of a point at infinity. -/
def conjPoint (z : OnePoint ℂ) : OnePoint ℂ := z.map (starRingEnd ℂ)

theorem conjPoint_conjPoint (z : OnePoint ℂ) : conjPoint (conjPoint z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg _ (Complex.conj_conj z)

theorem moebiusAtInfinity_conjMatrix (A : SL(2, ℂ)) (z : OnePoint ℂ) :
    moebiusAtInfinity (conjMatrix A) (conjPoint z) = conjPoint (moebiusAtInfinity A z) :=
  (OnePoint.map_smul (starRingEnd ℂ) (A : GL (Fin 2) ℂ) z).symm

theorem tupleSymbol_conjPoint (a b c d : OnePoint ℂ) :
    blochWignerHom (PreBloch.tupleSymbol ![conjPoint a, conjPoint b, conjPoint c, conjPoint d]) =
      -blochWignerHom (PreBloch.tupleSymbol ![a, b, c, d]) := by
  have key : ∀ a b : OnePoint ℂ, PreBloch.det (conjPoint a) (conjPoint b) =
      conj (PreBloch.det a b) := fun a b => by
    induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
      simp [conjPoint, PreBloch.det, PreBloch.coord]
  rw [blochWignerHom_tupleSymbol, blochWignerHom_tupleSymbol, ← blochWigner_conj]
  congr 1
  simp [PreBloch.crossRatio, key]

/-- **Complex conjugation** changes the sign of a corner. -/
theorem blochWignerHom_cornerSymbol_conj (Y : SL(2, ℂ)) (p a b : OnePoint ℂ) :
    blochWignerHom (cornerSymbol (conjMatrix Y) (conjPoint p) (conjPoint a) (conjPoint b)) =
      -blochWignerHom (cornerSymbol Y p a b) := by
  rw [cornerSymbol, cornerSymbol, map_sub, map_sub, ← map_inv, moebiusAtInfinity_conjMatrix,
    moebiusAtInfinity_conjMatrix, tupleSymbol_conjPoint, tupleSymbol_conjPoint]
  ring

variable {P : PD} {o : P.Orientation} {d₀ : P.Dart}

/-- **Representations with the volume of the knot are conjugate.** -/
theorem exists_forall_eq_conj
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hP : P.IsDiagramOfSphere o K) (hK : K.IsHyperbolic)
    {ρ ρ' : DehnGroup P d₀ →* SL(2, ℂ)} {f f' p p' : P.Dart → OnePoint ℂ}
    (ht : ∀ d, Matrix.trace (ρ (DehnGroup.meridian P d₀ d)).1 = 2)
    (ht' : ∀ d, Matrix.trace (ρ' (DehnGroup.meridian P d₀ d)).1 = 2)
    (hf : ∀ d y, moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = f d)
    (hf' : ∀ d y, moebiusAtInfinity (ρ' (DehnGroup.meridian P d₀ d)) y = y ↔ y = f' d)
    (hp : ∀ d, p (P.nextCorner d) = p d) (hp' : ∀ d, p' (P.nextCorner d) = p' d)
    (hY : ∀ d, moebiusAtInfinity (ρ (DehnGroup.of P d₀ d)) (p d) = p d)
    (hY' : ∀ d, moebiusAtInfinity (ρ' (DehnGroup.of P d₀ d)) (p' d) = p' d)
    (hv : |blochWignerHom (∑ d, sign d • cornerSymbol (ρ (DehnGroup.of P d₀ d)) (p d)
      (f (overDart d)) (f (underDart d)))| = (Hyperbolic.volume ↥K.complement).toReal)
    (h : blochWignerHom (∑ d, sign d • cornerSymbol (ρ' (DehnGroup.of P d₀ d)) (p' d)
        (f' (overDart d)) (f' (underDart d))) =
      blochWignerHom (∑ d, sign d • cornerSymbol (ρ (DehnGroup.of P d₀ d)) (p d)
        (f (overDart d)) (f (underDart d)))) :
    ∃ C : SL(2, ℂ), ∀ y, ρ' y = C * ρ y * C⁻¹ := by
  obtain ⟨L, hL, hD⟩ := hP
  obtain ⟨e⟩ := hL.nonempty_homeomorph_complement
  obtain ⟨S, hΓ, hS⟩ := hK
  have hc := PD.isConnected_of_numComponents_eq_one _ hD.numComponents_eq
  rw [toReal_volume_of_hasHyperbolicVolume Knot.Link.isOrientableManifold_complement
    (S.hasHyperbolicVolume hS)] at hv
  obtain ⟨φ, v, hv', hrigid⟩ := exists_forall_conj_of_sum_eq hD e hΓ hS d₀
  have main : ∀ {ρ ρ' : DehnGroup P d₀ →* SL(2, ℂ)} {B B' : SL(2, ℂ)},
      (∀ d, Matrix.trace (ρ (DehnGroup.meridian P d₀ d)).1 = 2) →
      (∀ d, Matrix.trace (ρ' (DehnGroup.meridian P d₀ d)).1 = 2) →
      (∀ y, moebius (ρ y) = moebius B * φ y * (moebius B)⁻¹) →
      (∀ y, moebius (ρ' y) = moebius B' * φ y * (moebius B')⁻¹) →
      ∃ C : SL(2, ℂ), ∀ y, ρ' y = C * ρ y * C⁻¹ := fun {ρ ρ' B B'} ht ht' hB hB' => by
    refine ⟨B' * B⁻¹, DFunLike.congr_fun (f := ρ')
      (g := (MulAut.conj (B' * B⁻¹)).toMonoidHom.comp ρ) <|
        MonoidHom.eq_of_eqOn_dense (DehnGroup.closure_range_meridian d₀ hc) ?_⟩
    rintro _ ⟨d, rfl⟩
    refine eq_of_moebius_eq ?_ ?_ ?_
    · rw [hB']
      show _ = moebius (B' * B⁻¹ * ρ (DehnGroup.meridian P d₀ d) * (B' * B⁻¹)⁻¹)
      simp only [map_mul, map_inv, hB]
      group
    · exact (ht' d).trans ((trace_conj _ _).trans (ht d)).symm
    · exact ((trace_conj _ _).trans (ht d)).trans_ne two_ne_zero
  rcases abs_eq_abs.1 (hv.trans hv'.symm) with h1 | h1
  · obtain ⟨B, hB⟩ := hrigid ρ f p hf hp hY h1
    obtain ⟨B', hB'⟩ := hrigid ρ' f' p' hf' hp' hY' (h.trans h1)
    exact main ht ht' hB hB'
  -- the complex conjugate representations have the value of the holonomy
  have key : ∀ {ρ : DehnGroup P d₀ →* SL(2, ℂ)} {f p : P.Dart → OnePoint ℂ},
      (∀ d y, moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = f d) →
      (∀ d, p (P.nextCorner d) = p d) →
      (∀ d, moebiusAtInfinity (ρ (DehnGroup.of P d₀ d)) (p d) = p d) →
      blochWignerHom (∑ d, sign d • cornerSymbol (ρ (DehnGroup.of P d₀ d)) (p d) (f (overDart d))
        (f (underDart d))) = -v →
      ∃ B : SL(2, ℂ), ∀ y, moebius ((conjMatrix.comp ρ) y) = moebius B * φ y * (moebius B)⁻¹ :=
    fun {ρ f p} hf hp hY hv => hrigid (conjMatrix.comp ρ) (fun d => conjPoint (f d))
      (fun d => conjPoint (p d)) (fun d y => by
        rw [← conjPoint_conjPoint y, MonoidHom.comp_apply, moebiusAtInfinity_conjMatrix,
          conjPoint_conjPoint, ← (Function.LeftInverse.injective conjPoint_conjPoint).eq_iff,
          conjPoint_conjPoint, hf, ← (Function.LeftInverse.injective conjPoint_conjPoint).eq_iff,
          conjPoint_conjPoint])
      (fun d => by rw [hp]) (fun d => by
        rw [MonoidHom.comp_apply, moebiusAtInfinity_conjMatrix, hY]) (by
        rw [← neg_eq_iff_eq_neg] at hv
        rw [← hv, map_sum, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [map_zsmul, map_zsmul, MonoidHom.comp_apply, blochWignerHom_cornerSymbol_conj, smul_neg])
  obtain ⟨B, hB⟩ := key hf hp hY h1
  obtain ⟨B', hB'⟩ := key hf' hp' hY' (h.trans h1)
  have htr : ∀ A : SL(2, ℂ), A.1.trace = 2 → (conjMatrix A).1.trace = 2 := fun A hA => by
    have h2 := (congrArg (starRingEnd ℂ) hA).trans (map_ofNat _ 2)
    simpa [conjMatrix, trace_fin_two] using h2
  obtain ⟨C, hC⟩ := main (fun d => htr _ (ht d)) (fun d => htr _ (ht' d)) hB hB'
  have hinv : ∀ A, conjMatrix (conjMatrix A) = A := fun A => by
    ext i j
    simp [conjMatrix]
  refine ⟨conjMatrix C, fun y => ?_⟩
  have h2 := congrArg conjMatrix (hC y)
  simpa only [MonoidHom.comp_apply, map_mul, map_inv, hinv] using h2

end KashaevVolumeConjecture.DiagramOctahedra

end
