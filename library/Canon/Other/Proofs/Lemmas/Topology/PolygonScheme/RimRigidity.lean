import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.BoundaryLift
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.MatchRefine
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Rigidity
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Sheeted.OfLift
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Sheeted.Rigid

/-!
# Polygon surfaces are rigid rel free rim

Two separated polygons whose free rims correspond by a homeomorphism carrying no end of a glued
side to an end of a glued side are homeomorphic extending it, inducing any given correspondence
of boundary path classes: refine them so that free sides match, lift to the covering with free
shifts, where the first polygon becomes a sheeted scheme with the keys of the second, and
descend.

## Main results

* `Canon.PolygonScheme.exists_homeomorph_of_boundaryPathIso`
-/

noncomputable section

open Set

namespace Canon.PolygonScheme

variable {α β : Type} {P : PolygonScheme Unit α PUnit.{1}} {T : PolygonScheme Unit β PUnit.{1}}

theorem exists_homeomorph_of_boundaryPathIso [Finite α] [Finite β] (hP : P.IsSeparated)
    (hT : T.IsSeparated) {b : freeRim.{0, 0, 0} P ≃ₜ freeRim.{0, 0, 0} T}
    (hb : ∀ a c, a ∈ P.word () → flipSide a ∈ P.word () → c ∈ T.word () →
      flipSide c ∈ T.word () → ∀ u : P.freeRim, P.rimIncl u = P.unshift.sidePt 1 a 0 →
        T.rimIncl (b u) ≠ T.unshift.sidePt 1 c 0)
    (Θ : BoundaryPathIso P.rimIncl T.rimIncl (b : C(P.freeRim, T.freeRim))) :
    ∃ (g : P.unshift.Realisation ≃ₜ T.unshift.Realisation)
      (hg : ∀ u, g (P.rimIncl u) = T.rimIncl (b u)),
      ∀ u v γ, Θ.toEquiv u v γ = quotientHomeomorphEquiv g (hg u) (hg v) γ := by
  obtain ⟨α', _, β', _, P', T', hP', hT', hp, ht, hpmem, htmem, b', B, _, hbb, _, ⟨M⟩⟩ :=
    exists_sideMatch hP hT b hb
  let φ : P.freeRim ≃ₜ P'.freeRim := hp.subtype fun x => (hpmem x).symm
  let φ' : T.freeRim ≃ₜ T'.freeRim := ht.subtype fun y => (htmem y).symm
  obtain rfl : b' = φ.symm.trans (b.trans φ') := Homeomorph.ext fun z => by
    obtain ⟨x, rfl⟩ := φ.surjective z
    exact (hbb x).trans (congrArg (fun w => φ' (b w)) (φ.symm_apply_apply x).symm)
  let Θ' : BoundaryPathIso P'.rimIncl T'.rimIncl
      ((φ.symm.trans (b.trans φ') : P'.freeRim ≃ₜ T'.freeRim) : C(P'.freeRim, T'.freeRim)) :=
    (Θ.precompHomeomorph hp.symm (φ.symm : C(P'.freeRim, P.freeRim)) fun _ => rfl).compHomeomorph
      ht (φ' : C(T.freeRim, T'.freeRim)) fun _ => rfl
  obtain ⟨S⟩ := M.nonempty_sheetLift hP' hT' Θ'
  obtain ⟨γ, _, Q, E₀, K, C, L, D, D', N, hN, hQ, hloop, hT₂, hM, hk, h₀, hpiece, hsh⟩ :=
    S.exists_sheeted hP' hT'
  obtain ⟨E₁, h₁⟩ := exists_iso_of_hasKeysOf N hN hQ hloop hT₂ hM M.turned hk
  obtain ⟨g, hg, hgΘ⟩ := S.exists_homeomorph_of_carries hP' hT' E₀ h₀ E₁ fun x i k hx => by
    obtain ⟨l, hl, e⟩ := h₁ x i k hx
    rw [hsh] at e
    exact ⟨l, hpiece ▸ hl, e⟩
  refine ⟨hp.trans (g.trans ht.symm), fun u => ?_, fun u v γ => ?_⟩
  · refine (congrArg ht.symm (hg (φ u))).trans (ht.symm_apply_eq.2 ?_)
    exact congrArg (fun w => T'.rimIncl (φ' (b w))) (φ.symm_apply_apply u)
  -- the correspondence is the refined one seen through the two refinements
  obtain ⟨u, rfl⟩ := φ.symm.surjective u
  obtain ⟨v, rfl⟩ := φ.symm.surjective v
  have hxs : ∀ z, hp.symm (P'.rimIncl z) = P.rimIncl (φ.symm z) := fun _ => rfl
  have hxt : ∀ z, ht (T.rimIncl z) = T'.rimIncl (φ' z) := fun _ => rfl
  refine (quotientHomeomorphEquiv ht (hxt _) (hxt _)).injective ?_
  obtain ⟨γ, rfl⟩ := (quotientHomeomorphEquiv hp.symm (hxs u) (hxs v)).surjective γ
  refine (hgΘ u v γ).trans ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk c => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
    ((ht.apply_symm_apply _).trans (congrArg g (hp.apply_symm_apply (c t)))).symm))

end Canon.PolygonScheme
