/-
Subordinate triangulations are classified up to moves by their solid tetrahedra.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Steps
import Canon.ThreeDIndex.Invariance.Proofs.Chain
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.CuspShift
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Subordinate
import Canon.ThreeDIndex.Invariance.Proofs.Solids

/-!
# Linking subordinate triangulations

A triangulation realises an equivariant choice of quadruple triangulations of the cells when it is
filled and its solid lifts in every cell are the simplices of the choice.  If triangulations that
realise one choice are linked and every step of choices is realised by linked triangulations, then
any two filled triangulations are linked, as any two choices are joined by steps.

## Main definitions

* `SpineCalculus.IsRealised`: a triangulation realises a choice.

## Main results

* `SpineCalculus.isIndexLinked_of_steps`: the reduction to steps.
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner
open scoped Manifold MatrixGroups OnePoint

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

/-- The triangulation with the ideal vertices `v` realises the choice `R`: it fills the cells and
its solid lifts in each cell are the simplices of `R`. -/
structure IsRealised (R : Space → Finset (Fin 4 → CuspSite hS g)) (T : GluedTetrahedra M)
    (v : T.Lift S → Fin 4 → OnePoint ℂ) : Prop where
  isOrientedIdeal : T.IsOrientedIdeal
  hasIdealVertices : ∀ L : T.Lift S, L.HasIdealVertices (v L)
  isFilled : IsFilled v {P | S.IsCanonicalCell g P}
  solid : ∀ x, IsVertex (cuspSites (hΓ := hS) hk h) x →
    quadruplePoints (solidQuadruples (hΓ := hS) v h hk x) = quadruplePoints (R x)

variable {h hk} {R : Space → Finset (Fin 4 → CuspSite hS g)} {T : GluedTetrahedra M}
  {v : T.Lift S → Fin 4 → OnePoint ℂ}

/-- A realised choice may be replaced by one with the same simplices. -/
theorem IsRealised.congr {R' : Space → Finset (Fin 4 → CuspSite hS g)}
    (hT : IsRealised h hk R T v)
    (e : ∀ x, IsVertex (cuspSites (hΓ := hS) hk h) x →
      quadruplePoints (R' x) = quadruplePoints (R x)) : IsRealised h hk R' T v :=
  ⟨hT.isOrientedIdeal, hT.hasIdealVertices, hT.isFilled,
    fun x hx => (hT.solid x hx).trans (e x hx).symm⟩

/-- The ideal vertices of a realisation are parabolic fixed points. -/
theorem IsRealised.isParabolicFixedPoint (hT : IsRealised h hk R T v) (L : T.Lift S) (i : Fin 4) :
    IsParabolicFixedPoint S.Γ (v L i) :=
  isParabolicFixedPoint_of_isFilled hS hT.isFilled L i

variable [T2Space M] [CompactSpace M]

/-- The development of a realisation. -/
def IsRealised.development (hT : IsRealised h hk R T v) :
    letI := cuspAction hS
    Development T S.Γ S.Cusp :=
  Lift.cuspDevelopment hS v hT.hasIdealVertices hT.isParabolicFixedPoint

/-- **Reduction to steps:** if realisations of one choice are linked and the two sides of every
step have linked realisations, then any two filled triangulations are linked. -/
theorem isIndexLinked_of_steps (hg : S.IsEqualVolumeSystem g) {A : Type*} [AddCommGroup A]
    (ξ : letI := cuspAction hS; Shift S.Γ S.Cusp A)
    (hsame : ∀ (R : Space → Finset (Fin 4 → CuspSite hS g)), IsQuadrupleChoice h hk R →
      ∀ (T : GluedTetrahedra M) v (T₁ : GluedTetrahedra M) v₁ (hT : IsRealised h hk R T v)
        (hT₁ : IsRealised h hk R T₁ v₁),
        letI := cuspAction hS; IsIndexLinked ξ hT.development hT₁.development)
    (hstep : ∀ (R R' : Space → Finset (Fin 4 → CuspSite hS g)), IsQuadrupleChoice h hk R →
      IsQuadrupleChoice h hk R' → IsCellStep h hk R R' →
      ∃ (T : GluedTetrahedra M) (v : _) (T₁ : GluedTetrahedra M) (v₁ : _)
        (hT : IsRealised h hk R T v) (hT₁ : IsRealised h hk R' T₁ v₁),
        letI := cuspAction hS; IsIndexLinked ξ hT.development hT₁.development)
    {T T₁ : GluedTetrahedra M} {v : T.Lift S → Fin 4 → OnePoint ℂ}
    {v₁ : T₁.Lift S → Fin 4 → OnePoint ℂ} (hT : T.IsOrientedIdeal) (hT₁ : T₁.IsOrientedIdeal)
    (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
    (hv₁ : ∀ L : T₁.Lift S, L.HasIdealVertices (v₁ L))
    (hfill : IsFilled v {P | S.IsCanonicalCell g P})
    (hfill₁ : IsFilled v₁ {P | S.IsCanonicalCell g P}) :
    letI := cuspAction hS
    IsIndexLinked ξ (Lift.cuspDevelopment hS v hv (isParabolicFixedPoint_of_isFilled hS hfill))
      (Lift.cuspDevelopment hS v₁ hv₁ (isParabolicFixedPoint_of_isFilled hS hfill₁)) := by
  let _ := cuspAction hS
  set Q := solidQuadruples (hΓ := hS) v h hk with hQdef
  set Q₁ := solidQuadruples (hΓ := hS) v₁ h hk
  have hQ : IsQuadrupleChoice h hk Q := isQuadrupleChoice_solidQuadruples h hk hv hg hfill
  obtain ⟨Q', hQ', hchain, hall⟩ :=
    hQ.exists_chain (isQuadrupleChoice_solidQuadruples h hk hv₁ hg hfill₁)
  have hTQ : IsRealised h hk Q T v := ⟨hT, hv, hfill, fun _ _ => rfl⟩
  have hT₁Q : IsRealised h hk Q' T₁ v₁ :=
    (⟨hT₁, hv₁, hfill₁, fun _ _ => rfl⟩ : IsRealised h hk Q₁ T₁ v₁).congr
      fun x hx => by rw [hall x hx]
  suffices key : ∀ P, Relation.ReflTransGen
      (fun P P' => IsQuadrupleChoice h hk P' ∧ IsCellStep h hk P P') Q P →
      IsQuadrupleChoice h hk P ∧ ∀ U w (hU : IsRealised h hk P U w),
        IsIndexLinked ξ hTQ.development hU.development from
    (key Q' hchain).2 T₁ v₁ hT₁Q
  intro P hP
  induction hP with
  | refl => exact ⟨hQ, fun U w hU => hsame Q hQ T v U w hTQ hU⟩
  | @tail P P' _ hPP' ih =>
    refine ⟨hPP'.1, fun U w hU => ?_⟩
    obtain ⟨U₀, w₀, U₁, w₁, hU₀, hU₁, hlink⟩ := hstep P P' ih.1 hPP'.1 hPP'.2
    exact ((ih.2 U₀ w₀ hU₀).trans hlink).trans (hsame P' hPP'.1 U₁ w₁ U w hU₁ hU)

end SpineCalculus

end
