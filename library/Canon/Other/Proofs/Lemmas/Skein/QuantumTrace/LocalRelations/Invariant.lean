import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassSum
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.RelationPosition
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LocalRelations
import Canon.Other.Proofs.Lemmas.Skein.Stated.Relators

/-!
# Relations of invariants made of state sums

An invariant of isotopy which on tangles with inverse images in the pieces of a cut surface is the
state sum of values in the pieces satisfies every relation that these values satisfy, when the
cuts are zero lines of bands and the tangles admissible there have inverse images. In particular
the invariant made of state sums of classes satisfies the relations of the stated skein algebra.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {ι : Type*} [Finite ι]
  {b : ι → LevelBand S.punctured} (hb : Pairwise (Disjoint on fun e => (b e).range))
  (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
  (hlift : ∀ α : StatedTangle S.punctured, IsAdmissible b (fun _ => 0) α.strands →
    ∃ β, G.IsPreimage α.toTangle β)
  {R : Type*} [CommRing R] {B : Fin G.numPieces → Type*} [∀ k, AddCommMonoid (B k)]
  [∀ k, Module R (B k)] {v : ∀ k, StatedTangle (G.piece k).punctured → B k}
  (hv : ∀ k a a', StatedTangle.IsIsotopic a a' → v k a = v k a')
  {W : StatedTangle S.punctured → ⨂[R] k, B k}
  (hiso : ∀ α α', α.IsIsotopic α' → W α = W α')
  (hval : ∀ α β, G.IsPreimage α.toTangle β → W α = G.stateValue R v α β)
include hb hcuts hlift hv hiso hval

/-- An invariant of state sums satisfies a crossing relation of the pieces. -/
theorem invariant_kauffmanTriple {x y : R}
    (hrel : ∀ k a aA aB, IsStatedKauffmanTriple (G.piece k).puncturedOrientation a aA aB →
      v k a = x • v k aA + y • v k aB)
    {α αA αB : StatedTangle S.punctured}
    (h : IsStatedKauffmanTriple S.puncturedOrientation α αA αB) :
    W α = x • W αA + y • W αB := by
  obtain ⟨ψ, c, r, K, E, hψ, hcol, h₀, h₁, h₂⟩ := h
  obtain ⟨ψ', K', E', β, hψ', hoff, hcol', hβ⟩ := exists_plane_position hb hψ hcol
    (α := ![α, αA, αB]) (M := ![crossingModel, smoothingModelA, smoothingModelB])
    (e := fun _ => ∅) (fun _ q hq => hq.elim) fun j => by
      fin_cases j <;> assumption
  obtain ⟨δ₀, hδ₀⟩ := hlift _ (hβ 0).2.2
  obtain ⟨δ₁, hδ₁⟩ := hlift _ (hβ 1).2.2
  obtain ⟨δ₂, hδ₂⟩ := hlift _ (hβ 2).2.2
  rw [hiso α _ (hβ 0).1, hiso αA _ (hβ 1).1, hiso αB _ (hβ 2).1, hval _ _ hδ₀, hval _ _ hδ₁,
    hval _ _ hδ₂]
  exact stateValue_kauffmanTriple hv hrel hψ' (fun p => hcuts _ (hoff p)) hcol' (hβ 0).2.1
    (hβ 1).2.1 (hβ 2).2.1 hδ₀ hδ₁ hδ₂

/-- An invariant of state sums splits off a trivial loop as the values in the pieces do. -/
theorem invariant_trivialLoop {d : R}
    (hrel : ∀ k a' a, IsStatedTrivialLoop (G.piece k).puncturedOrientation a' a →
      v k a = d • v k a')
    {γ α : StatedTangle S.punctured} (h : IsStatedTrivialLoop S.puncturedOrientation γ α) :
    W α = d • W γ := by
  obtain ⟨ψ, c, r, hψ, hcol, h₀⟩ := h
  have hγ : AgreesInColumn (ψ ∘ Skein.planePoint) modelBox c r γ.support γ.statedEnds ∅ ∅ γ := by
    simp [AgreesInColumn, columnPiece, columnEnds]
  obtain ⟨ψ', K', E', β, hψ', hoff, hcol', hβ⟩ := exists_plane_position hb hψ hcol
    (α := ![α, γ]) (M := ![unknotModel, ∅]) (e := fun _ => ∅) (fun _ q hq => hq.elim)
    fun j => by fin_cases j <;> assumption
  obtain ⟨δ₀, hδ₀⟩ := hlift _ (hβ 0).2.2
  obtain ⟨δ₁, hδ₁⟩ := hlift _ (hβ 1).2.2
  have hK : (β 1).support = K' := by simpa [AgreesInColumn, columnPiece] using (hβ 1).2.1.1
  have hE : (β 1).statedEnds = E' := by simpa [AgreesInColumn, columnEnds] using (hβ 1).2.1.2
  rw [hiso α _ (hβ 0).1, hiso γ _ (hβ 1).1, hval _ _ hδ₀, hval _ _ hδ₁]
  exact stateValue_trivialLoop hv hrel hψ' (fun p => hcuts _ (hoff p)) (hK ▸ hcol')
    (hK ▸ hE ▸ (hβ 0).2.1) hδ₀ hδ₁

/-- An invariant of state sums splits off a small arc at the boundary as the values in the pieces
do. -/
theorem invariant_capExtension {ε ε' : ℤˣ} {x : R}
    (hrel : ∀ k a' a, IsCapExtension (G.piece k).puncturedOrientation ε ε' a' a →
      v k a = x • v k a')
    {γ α : StatedTangle S.punctured} (h : IsCapExtension S.puncturedOrientation ε ε' γ α) :
    W α = x • W γ := by
  obtain ⟨ψ, c, r, hψ, hcol, hgap, h₀⟩ := h
  have hγ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r γ.support γ.statedEnds ∅ ∅ γ := by
    simp [AgreesInColumn, columnPiece, columnEnds]
  obtain ⟨ψ', K', E', β, hψ', hoff, hcol', hgap', hβ⟩ := exists_halfPlane_position hb hψ hcol
    hgap (α := ![α, γ]) (M := ![capModel, ∅]) (e := ![{(capHighEnd, ε), (capLowEnd, ε')}, ∅])
    (fun j q hq => by
      fin_cases j
      · rcases hq with rfl | rfl <;> refine ⟨by simp [capHighEnd, capLowEnd], fun i => ?_⟩ <;>
          fin_cases i <;> simp [capHighEnd, capLowEnd, abs_lt] <;> norm_num
      · exact hq.elim)
    fun j => by fin_cases j <;> assumption
  obtain ⟨δ₀, hδ₀⟩ := hlift _ (hβ 0).2.2
  obtain ⟨δ₁, hδ₁⟩ := hlift _ (hβ 1).2.2
  have hK : (β 1).support = K' := by simpa [AgreesInColumn, columnPiece] using (hβ 1).2.1.1
  have hE : (β 1).statedEnds = E' := by simpa [AgreesInColumn, columnEnds] using (hβ 1).2.1.2
  rw [hiso α _ (hβ 0).1, hiso γ _ (hβ 1).1, hval _ _ hδ₀, hval _ _ hδ₁]
  exact stateValue_capExtension hv hrel hψ' (fun p => hcuts _ (hoff p)) (hK ▸ hcol')
    (hK ▸ hgap') (hK ▸ hE ▸ (hβ 0).2.1) hδ₀ hδ₁

/-- An invariant of state sums satisfies the relation of boundary triples of the pieces. -/
theorem invariant_boundaryTriple {x y : R}
    (hrel : ∀ k a a' a'', IsBoundaryTriple (G.piece k).puncturedOrientation a a' a'' →
      v k a = x • v k a' + y • v k a'')
    {α α' γ : StatedTangle S.punctured}
    (h : IsBoundaryTriple S.puncturedOrientation α α' γ) : W α = x • W α' + y • W γ := by
  obtain ⟨ψ, c, r, K, E, hψ, hcol, hgap, h₀, h₁, h₂⟩ := h
  obtain ⟨ψ', K', E', β, hψ', hoff, hcol', hgap', hβ⟩ := exists_halfPlane_position hb hψ hcol
    hgap (α := ![α, α', γ]) (M := ![strandsModel, strandsModel, turnbackModel])
    (e := ![{(strandHighEnd, -1), (strandLowEnd, 1)}, {(strandHighEnd, 1), (strandLowEnd, -1)},
      ∅])
    (fun j q hq => by
      fin_cases j
      all_goals first
        | exact hq.elim
        | rcases hq with rfl | rfl <;>
            refine ⟨by simp [strandHighEnd, strandLowEnd], fun i => ?_⟩ <;>
            fin_cases i <;> simp [strandHighEnd, strandLowEnd, abs_lt] <;> norm_num)
    fun j => by fin_cases j <;> assumption
  obtain ⟨δ₀, hδ₀⟩ := hlift _ (hβ 0).2.2
  obtain ⟨δ₁, hδ₁⟩ := hlift _ (hβ 1).2.2
  obtain ⟨δ₂, hδ₂⟩ := hlift _ (hβ 2).2.2
  rw [hiso α _ (hβ 0).1, hiso α' _ (hβ 1).1, hiso γ _ (hβ 2).1, hval _ _ hδ₀, hval _ _ hδ₁,
    hval _ _ hδ₂]
  exact stateValue_boundaryTriple hv hrel hψ' (fun p => hcuts _ (hoff p)) hcol' hgap'
    (hβ 0).2.1 (hβ 1).2.1 (hβ 2).2.1 hδ₀ hδ₁ hδ₂

omit hv hiso hval in
/-- An invariant made of state sums of classes satisfies the relations of the stated skein
algebra. -/
theorem classInvariant_relations (u : Rˣ)
    {U : StatedTangle S.punctured → ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u}
    (hU : ∀ α α', α.IsIsotopic α' → U α = U α')
    (hpre : ∀ α β, G.IsPreimage α.toTangle β → U α = G.classSum u α β) :
    (∀ α αA αB, IsStatedKauffmanTriple S.puncturedOrientation α αA αB →
      U α = ((u ^ 2 : Rˣ) : R) • U αA + (↑(u ^ 2)⁻¹ : R) • U αB) ∧
    (∀ β α, IsStatedTrivialLoop S.puncturedOrientation β α →
      U α = -(((u ^ 2 : Rˣ) : R) ^ 2 + (↑(u ^ 2)⁻¹ : R) ^ 2) • U β) ∧
    (∀ β α, IsCapExtension S.puncturedOrientation 1 (-1) β α → U α = (↑u⁻¹ : R) • U β) ∧
    (∀ ε β α, IsCapExtension S.puncturedOrientation ε ε β α → U α = 0) ∧
    ∀ α α' β, IsBoundaryTriple S.puncturedOrientation α α' β →
      U α = (u : R) ^ 4 • U α' + (↑u⁻¹ : R) • U β := by
  have hmk : ∀ k (a a' : StatedTangle (G.piece k).punctured), a.IsIsotopic a' →
      StatedSkeinAlgebra.mk (R := R) (G.piece k).puncturedOrientation u a =
        StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation u a' :=
    fun _ _ _ => StatedSkeinAlgebra.mk_eq_of_isIsotopic
  exact ⟨fun _ _ _ => invariant_kauffmanTriple hb hcuts hlift hmk hU hpre
      fun k _ _ _ => StatedSkeinAlgebra.mk_kauffman,
    fun _ _ => invariant_trivialLoop hb hcuts hlift hmk hU hpre
      fun k _ _ => StatedSkeinAlgebra.mk_trivialLoop,
    fun _ _ => invariant_capExtension hb hcuts hlift hmk hU hpre
      fun k _ _ => StatedSkeinAlgebra.mk_capExtension,
    fun ε β α h => (invariant_capExtension hb hcuts hlift hmk hU hpre (x := (0 : R))
      (fun k _ _ h => (StatedSkeinAlgebra.mk_capExtension_self h).trans (zero_smul _ _).symm)
      h).trans (zero_smul _ _),
    fun _ _ _ => invariant_boundaryTriple hb hcuts hlift hmk hU hpre
      fun k _ _ _ => StatedSkeinAlgebra.mk_boundaryTriple⟩

end Canon.SurfaceGluing

end
