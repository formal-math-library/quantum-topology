import Canon.Other.Proofs.Lemmas.Algebra.LeadingTerm.UnitLead
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.UnitLead
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningRelations
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.UnslideIsotopy
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms

/-!
# Simple multicurves are a basis of the Muller algebra of a triangulated surface

Move simple multicurves off the marked points and count their crossings with the edges of an ideal
triangulation. If slid multicurves with equal counts differ by a motion of the surface, and a map
to the quantum torus of the triangulation gives each multicurve these counts as unit lead, then the
map is injective on the span of multicurves and their classes are independent.

## Main results

* `Canon.BasedQuantumTorus.injective_of_hasUnitLead`
* `Canon.MarkedSurface.MullerAlgebra.injective_of_slideMotions`
-/

noncomputable section

open Set MulOpposite
open scoped Manifold ContDiff

namespace Canon

/-- A linear map to a quantum torus which gives the members of a spanning set unit leads that
tell them apart is injective, and the spanning set is independent. -/
theorem BasedQuantumTorus.injective_of_hasUnitLead {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] {u : Rˣ} {Λ : Matrix ι ι ℤ} {M : Type*} [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] BasedQuantumTorus u Λ) {s : Set M} (hs : Submodule.span R s = ⊤)
    {e : M → ι → ℤ} (hlead : ∀ x ∈ s, HasUnitLead (φ x) (e x)) (he : InjOn e s) :
    Function.Injective φ ∧ LinearIndepOn R id s := by
  have hind : LinearIndependent R (φ ∘ ((↑) : s → M)) :=
    (basis u Λ).linearIndependent_of_isUnit_lead (m := fun x : s => e x)
      (fun x y h => Subtype.ext (he x.2 y.2 h)) (fun x => (hlead _ x.2).1)
      fun x => (hlead _ x.2).2
  refine ⟨LinearMap.ker_eq_bot.1 ?_, hind.of_comp φ⟩
  have h := Submodule.range_ker_disjoint hind
  rwa [Subtype.range_coe, hs, disjoint_iff, top_inf_eq] at h

namespace MarkedSurface

variable {S : MarkedSurface}

/-- The numbers of points of a set in the punctured surface on the edges of an ideal
triangulation. -/
def ShiftBoxes.edgePoints (T : IdealTriangulation S) (X : Set S.punctured) (e : Fin T.numEdges) :
    ℕ :=
  (Subtype.val '' X ∩ (T.edge e).inner).ncard

/-- A motion of the punctured surface from the identity which keeps the ends of a slid diagram on
their landing intervals. -/
def ShiftBoxes.IsSlideMotion (B : ShiftBoxes S) (G : CurveDiagram S)
    (Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured) : Prop :=
  ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
  (∀ x, Φ 0 x = x) ∧
  ∀ i (hi : G.isArc i = true) b s, (Φ s (B.slidePunctured G i (endParam b)) : S.carrier) ∈
    B.landing ⟨_, G.isTransverse.end_mem_marked hi b⟩

open Skein BasedQuantumTorus in
/-- A map of the Muller algebra to the quantum torus of a triangulation is injective, and the
classes of simple multicurves with simultaneous ends are independent, if these classes span, each
slid simple multicurve can be moved into a normal position `N`, the map gives a multicurve in
normal position the numbers of its points on the edges as unit lead, and two of them with equal
numbers differ by a motion. -/
theorem MullerAlgebra.injective_of_slideMotions {k : Type*} [CommRing k] {v : kˣ}
    (B : ShiftBoxes S) (T : IdealTriangulation S) (N : Set S.punctured → Prop)
    (μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ)
    (hspan : Submodule.span k
      (mk k v '' {L : Link S | L.IsIrreducible ∧ ∀ i t, L.height i t = 0}) = ⊤)
    (hnormal : ∀ G : CurveDiagram S, G.IsIrreducible →
      ∃ Φ, B.IsSlideMotion G Φ ∧ N (Φ 1 '' B.slidImage G))
    (hlead : ∀ (G : CurveDiagram S) (hG : G.IsCrossingless), N (B.slidImage G) →
      HasUnitLead (unop (μ (mk k v hG.flatLink)))
        fun e => (ShiftBoxes.edgePoints T (B.slidImage G) e : ℤ))
    (hmove : ∀ G G' : CurveDiagram S, G.IsCrossingless → G'.IsCrossingless →
      N (B.slidImage G) → N (B.slidImage G') →
      ShiftBoxes.edgePoints T (B.slidImage G) = ShiftBoxes.edgePoints T (B.slidImage G') →
      ∃ Φ, B.IsSlideMotion G Φ ∧ Φ 1 '' B.slidImage G = B.slidImage G') :
    Function.Injective μ ∧
      LinearIndepOn k id (mk k v '' {L : Link S | L.IsIrreducible ∧ ∀ i t, L.height i t = 0}) := by
  classical
  have hclass : ∀ {G G' : CurveDiagram S} (hG : G.IsCrossingless) (hG' : G'.IsCrossingless),
      N (B.slidImage G) → N (B.slidImage G') →
      ShiftBoxes.edgePoints T (B.slidImage G) = ShiftBoxes.edgePoints T (B.slidImage G') →
      mk k v hG.flatLink = mk k v hG'.flatLink := by
    intro G G' hG hG' hN hN' h
    obtain ⟨Φ, ⟨hΦ, h0, hland⟩, h1⟩ := hmove G G' hG hG' hN hN' h
    exact mk_eq_of_isHomotopic (CurveDiagram.IsCrossingless.flatLink_isHomotopic_of_isIsotopic
      (B.isIsotopic_of_slide_motion Φ hΦ hG h0 hland h1) hG hG')
  set P := {L : Link S | L.IsIrreducible ∧ ∀ i t, L.height i t = 0}
  have hrep : ∀ x ∈ mk k v '' P, ∃ (G : CurveDiagram S) (hG : G.IsCrossingless),
      N (B.slidImage G) ∧ x = mk k v hG.flatLink := by
    rintro _ ⟨L, ⟨hL, hL0⟩, rfl⟩
    obtain ⟨Φ, ⟨hΦ, h0, hland⟩, hN⟩ := hnormal _ hL
    obtain ⟨G₁, hG₁, hiso, himg, -⟩ := B.exists_diagram_of_slide_motion Φ hΦ hL.1 h0 hland
    refine ⟨G₁, hG₁, himg ▸ hN,
      (mk_eq_of_isHomotopic (L := L) (L' := hL.1.flatLink) (.of_eq rfl ?_)).trans
      (mk_eq_of_isHomotopic
        (CurveDiagram.IsCrossingless.flatLink_isHomotopic_of_isIsotopic hiso hL.1 hG₁))⟩
    refine Eq.trans ?_ hL.1.flatLink_isOver.symm
    exact funext fun _ => funext₂ fun _ _ =>
      eq_false (Link.not_isOver_of_const (r := 0) fun i t => hL0 i t)
  let e : MullerAlgebra S k v → Fin T.numEdges → ℤ := fun x =>
    if h : x ∈ mk k v '' P then
      fun i => ShiftBoxes.edgePoints T (B.slidImage (hrep x h).choose) i else 0
  obtain ⟨hinj, hind⟩ := injective_of_hasUnitLead
    ((opLinearEquiv k).symm.toLinearMap ∘ₗ μ.toLinearMap) hspan (e := e) (fun x hx => by
      obtain ⟨hG, hN, hx'⟩ := (hrep x hx).choose_spec
      simp only [e, dif_pos hx]
      conv => arg 1; rw [hx']
      exact hlead _ hG hN) (fun x hx y hy h => by
      obtain ⟨hG, hN, hx'⟩ := (hrep x hx).choose_spec
      obtain ⟨hG', hN', hy'⟩ := (hrep y hy).choose_spec
      rw [hx', hy']
      refine hclass hG hG' hN hN' (funext fun i => ?_)
      simp only [e, dif_pos hx, dif_pos hy] at h
      exact_mod_cast congrFun h i)
  exact ⟨fun x y h => hinj (congrArg unop h), hind⟩

end MarkedSurface

end Canon

end
