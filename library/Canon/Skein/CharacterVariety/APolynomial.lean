import Canon.Skein.CharacterVariety.Scheme
import Canon.Skein.CharacterVariety.Torus
import Canon.Topology.ThreeManifold.KnotComplement
import Mathlib.Analysis.Convex.Exposed
import Mathlib.RingTheory.Spectrum.Maximal.Topology

open scoped Manifold

noncomputable section

open scoped MatrixGroups

namespace Skein

universe u v

variable {π : Type u} {π' : Type v} [Group π] [Group π']

def characterRingMap (φ : π →* π') : characterRing ℂ 2 π →ₐ[ℂ] characterRing ℂ 2 π' :=
  let L : SLRepRing ℂ 2 π →ₐ[ℂ] SLRepRing ℂ 2 π' := SLRepRing.lift ((universalRep ℂ 2 π').comp φ)
  have ent {H : Type u} {S : Type v} [Group H] [CommRing S] [Algebra ℂ S] (ρ : H →* SL(2, S))
      (h : H) (i j : Fin 2) : SLRepRing.lift (R := ℂ) ρ (Ideal.Quotient.mk (slRepIdeal ℂ 2 H)
        (MvPolynomial.X (h, i, j))) = (ρ h : Matrix (Fin 2) (Fin 2) S) i j :=
    MvPolynomial.aeval_X (R := ℂ) (fun y : H × Fin 2 × Fin 2 =>
      (ρ y.1 : Matrix (Fin 2) (Fin 2) S) y.2.1 y.2.2) (h, i, j)
  have key (g : π) : L.mapMatrix (universalRep ℂ 2 π g : Matrix (Fin 2) (Fin 2) _) =
      (universalRep ℂ 2 π' (φ g) : Matrix (Fin 2) (Fin 2) _) := Matrix.ext fun i j => ent _ g i j
  have keyB (M : GL (Fin 2) ℂ) : L.mapMatrix ((Matrix.GeneralLinearGroup.map
      (algebraMap ℂ (SLRepRing ℂ 2 π)) M : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _) =
      (Matrix.GeneralLinearGroup.map (algebraMap ℂ (SLRepRing ℂ 2 π')) M : GL (Fin 2) _) :=
    Matrix.ext fun i j => L.commutes ((M : Matrix (Fin 2) (Fin 2) ℂ) i j)
  have hL (A : GL (Fin 2) ℂ) : (conjAction ℂ 2 π' A).comp L = L.comp (conjAction ℂ 2 π A) := by
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun ⟨g, i, j⟩ => ?_)
    have e' {H S : Type v} [Group H] [CommRing S] [Algebra ℂ S] (ρ : H →* SL(2, S))
        (h : H) (i j : Fin 2) : SLRepRing.lift (R := ℂ) ρ (Ideal.Quotient.mk (slRepIdeal ℂ 2 H)
          (MvPolynomial.X (h, i, j))) = (ρ h : Matrix (Fin 2) (Fin 2) S) i j :=
      MvPolynomial.aeval_X (R := ℂ) (fun y : H × Fin 2 × Fin 2 =>
        (ρ y.1 : Matrix (Fin 2) (Fin 2) S) y.2.1 y.2.2) (h, i, j)
    have e {H S : Type u} [Group H] [CommRing S] [Algebra ℂ S] (ρ : H →* SL(2, S))
        (h : H) (i j : Fin 2) : SLRepRing.lift (R := ℂ) ρ (Ideal.Quotient.mk (slRepIdeal ℂ 2 H)
          (MvPolynomial.X (h, i, j))) = (ρ h : Matrix (Fin 2) (Fin 2) S) i j :=
      MvPolynomial.aeval_X (R := ℂ) (fun y : H × Fin 2 × Fin 2 =>
        (ρ y.1 : Matrix (Fin 2) (Fin 2) S) y.2.1 y.2.2) (h, i, j)
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, conjAction]
    rw [show L (Ideal.Quotient.mk _ (MvPolynomial.X (g, i, j))) =
      Ideal.Quotient.mk _ (MvPolynomial.X (φ g, i, j)) from ent _ g i j, e', e]
    change (((Matrix.GeneralLinearGroup.map (algebraMap ℂ (SLRepRing ℂ 2 π')) A)⁻¹).val *
      (universalRep ℂ 2 π' (φ g)).val *
        (Matrix.GeneralLinearGroup.map (algebraMap ℂ (SLRepRing ℂ 2 π')) A).val) i j =
      (L.mapMatrix (((Matrix.GeneralLinearGroup.map (algebraMap ℂ (SLRepRing ℂ 2 π)) A)⁻¹).val *
        (universalRep ℂ 2 π g).val *
          (Matrix.GeneralLinearGroup.map (algebraMap ℂ (SLRepRing ℂ 2 π)) A).val)) i j
    rw [map_mul, map_mul, ← map_inv, ← map_inv, keyB, keyB, key]
  (L.comp (characterRing ℂ 2 π).val).codRestrict _ fun x => Algebra.mem_iInf.2 fun A =>
    (AlgHom.mem_equalizer _ _ _).2 <| by
      have hx := (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 x.2 A)
      change (conjAction ℂ 2 π' A).comp L (x : SLRepRing ℂ 2 π) = L x
      rw [hL, AlgHom.comp_apply, hx, AlgHom.id_apply]












def torusInvolutionSetoid : Setoid (ℂˣ × ℂˣ) where
  r q q' := q' = q ∨ q' = torusDeck q
  iseqv := ⟨fun _ => Or.inl rfl, fun h => by rcases h with rfl | rfl <;>
    simp only [torusDeck, inv_inv, Prod.mk.eta, true_or, or_true],
    fun h h' => by rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;>
      simp only [torusDeck, inv_inv, Prod.mk.eta, true_or, or_true]⟩

abbrev TorusCharacterQuotient : Type := Quotient torusInvolutionSetoid

def torusQuotientMap : TorusCharacterQuotient → torusCharacterVariety :=
  Quotient.lift torusCover fun q q' h => by
    rcases h with rfl | rfl
    · rfl
    · refine Subtype.ext (funext fun k => ?_)
      fin_cases k <;> simp only [torusCover, torusTraceCoords, diagonalSL2, Matrix.trace_fin_two,
        Fin.isValue, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, torusDeck, map_inv, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons,
        Matrix.smul_cons, smul_eq_mul, mul_neg, Matrix.smul_empty, Matrix.tail_cons, neg_smul,
        Matrix.neg_cons, neg_neg, Matrix.neg_empty, Matrix.empty_vecMul, add_zero, Matrix.add_cons,
        Matrix.empty_add_empty, Matrix.empty_mul, Equiv.symm_apply_apply] <;> ring

def peripheralTraceMap (m ℓ : π) (h : Commute m ℓ) :
    TorusCharacterRing →ₐ[ℂ] characterRing ℂ 2 π :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![characterTrace ℂ 2 π ℓ, characterTrace ℂ 2 π m,
      characterTrace ℂ 2 π (ℓ * m)]) fun f hf => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    have fricke {S : Type u} [CommRing S] (A B : Matrix (Fin 2) (Fin 2) S) :
        (A * B * A.adjugate * B.adjugate).trace = B.det * A.trace ^ 2 + A.det * B.trace ^ 2 +
          (A * B).trace ^ 2 - A.trace * B.trace * (A * B).trace - 2 * A.det * B.det := by
      simp only [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.det_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      ring
    set A := (universalRep ℂ 2 π ℓ : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 π))
    set B := (universalRep ℂ 2 π m : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 π))
    have hA : A.det = 1 := (universalRep ℂ 2 π ℓ).2
    have hB : B.det = 1 := (universalRep ℂ 2 π m).2
    have hAB : A * B = B * A := by
      simp only [A, B, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, h.symm.eq]
    have h1 : A * B * A.adjugate * B.adjugate = 1 := by
      rw [hAB, mul_assoc B, Matrix.mul_adjugate, hA, one_smul, mul_one, Matrix.mul_adjugate, hB,
        one_smul]
    have h2 := fricke A B
    rw [h1, hA, hB, Matrix.trace_one, Fintype.card_fin] at h2
    rw [map_mul]
    refine mul_eq_zero_of_right _ (Subtype.ext ?_)
    simp only [torusCharPoly, map_sub, map_add, map_pow, map_mul, MvPolynomial.aeval_X, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_pow,
      Subalgebra.coe_mul, ZeroMemClass.coe_zero]
    change A.trace ^ 2 + B.trace ^ 2 +
      (universalRep ℂ 2 π (ℓ * m) : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 π)).trace ^ 2 -
      A.trace * B.trace *
        (universalRep ℂ 2 π (ℓ * m) : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 π)).trace - 4 = 0
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul]
    push_cast at h2
    linear_combination -h2

def dehnFillingLocus (m ℓ : π) (p q : ℤ) : Set (sl2CharacterVariety π) :=
  {x | ∀ γ, characterTrace ℂ 2 π (γ * m ^ p * ℓ ^ q) - characterTrace ℂ 2 π γ ∈ x.asIdeal}



















def eigenvalueLocus (m ℓ : π) : Set (ℂˣ × ℂˣ) :=
  {q | ∃ ρ : π →* SL(2, ℂ), torusTraceCoords (ρ ℓ) (ρ m) = (torusCover q : Fin 3 → ℂ)}


















/-- The Newton polygon of a finitely supported family `z` of coefficients indexed by `ℤ²`: the
convex hull in `ℝ²` of its support `{(p, q) | z (p, q) ≠ 0}`. The family may be an element of the
skein algebra of the torus written in the basis `e_{p,q}`, or a Laurent polynomial in two commuting
variables; the first index goes on the first axis, so the statement using it fixes which variable
that is. For `z = 0`, which the source leaves out, the polygon is empty.

See more: detcherry-kalfagianni-sikora-small-manifolds p.16
See more: detcherry-kalfagianni-sikora-small-manifolds p.16 -/
def newtonPolygon {R : Type*} [Zero R] (z : ℤ × ℤ →₀ R) : Set (ℝ × ℝ) :=
  convexHull ℝ ((fun a : ℤ × ℤ => ((a.1 : ℝ), (a.2 : ℝ))) '' (z.support : Set (ℤ × ℤ)))

/-- `p/q` is a slope of the polygon `P ⊆ ℝ²`: some side of `P` is parallel to `(p, q)`, with `p`
the first coordinate and `q` the second (so the slope is `∞` when `q = 0`). A side is an exposed
face of `P` with at least two points that lies on one line; a segment has itself as its only
side and a point has none, so degenerate polygons are allowed. The pair `(p, q)` need not be
primitive: every nonzero integer multiple of the primitive direction of a side gives the same
slope, and `(0, 0)` is never a slope.

See more: detcherry-kalfagianni-sikora-small-manifolds p.16
See more: detcherry-kalfagianni-sikora-small-manifolds p.16 -/
def IsPolygonSlope (P : Set (ℝ × ℝ)) (p q : ℤ) : Prop :=
  ∃ B, IsExposed ℝ P B ∧ (∃ u ∈ B, ∃ v ∈ B, u ≠ v) ∧
    ∀ u ∈ B, ∀ v ∈ B, ∃ t : ℝ, v - u = t • ((p : ℝ), (q : ℝ))

end Skein

namespace FigureEightKnotGroup

def psi (μ : ℂˣ) (τ : ℂ) : FreeGroup (Fin 2) →* SL(2, ℂ) :=
  FreeGroup.lift ![⟨!![(μ : ℂ), 1; 0, ((μ⁻¹ : ℂˣ) : ℂ)], by
      simp only [Units.val_inv_eq_inv_val, Matrix.det_fin_two_of, ne_eq, Units.ne_zero,
        not_false_eq_true, mul_inv_cancel₀, mul_zero, sub_zero]⟩,
    ⟨!![(μ : ℂ), 0; τ, ((μ⁻¹ : ℂˣ) : ℂ)], by
      simp only [Units.val_inv_eq_inv_val, Matrix.det_fin_two_of, ne_eq, Units.ne_zero,
        not_false_eq_true, mul_inv_cancel₀, zero_mul, sub_zero]⟩]

def longitude : FreeGroup (Fin 2) :=
  word * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹

def longitudeTrace (μ : ℂˣ) (τ : ℂ) : ℂ :=
  Matrix.trace (psi μ τ longitude : Matrix (Fin 2) (Fin 2) ℂ)

def IsLongitudeEigenvalue (μ : ℂˣ) (τ : ℂ) (l : ℂˣ) : Prop :=
  longitudeTrace μ τ = l + ((l⁻¹ : ℂˣ) : ℂ)

def nonAbelianLocus : Set (ℂˣ × ℂ) :=
  {x | x.2 ^ 2 + (3 - (x.1 : ℂ) ^ 2 - ((x.1⁻¹ : ℂˣ) : ℂ) ^ 2) * (1 - x.2) = 0}

def abelianComponent : Set (Skein.sl2CharacterVariety FigureEightKnotGroup) :=
  {x | Skein.sl2CharacterVariety.IsAbelian x}

def nonAbelianComponent : Set (Skein.sl2CharacterVariety FigureEightKnotGroup) :=
  {x | ∃ y ∈ nonAbelianLocus, ∃ ρ : FigureEightKnotGroup →* SL(2, ℂ),
    (∀ i, ρ (PresentedGroup.of i) = psi y.1 y.2 (FreeGroup.of i)) ∧
      Skein.sl2CharacterVariety.mk ρ = x}

def inverseMap (q : ℂˣ × ℂˣ) : ℂˣ × ℂ :=
  (q.2, ((q.2 : ℂ) ^ 2 - 1) * (1 - q.1) / (q.1 + (q.2 : ℂ) ^ 2))

end FigureEightKnotGroup
