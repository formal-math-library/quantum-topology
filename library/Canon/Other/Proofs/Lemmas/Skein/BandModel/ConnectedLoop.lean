import Canon.Other.Proofs.Lemmas.Skein.BandModel.Realisation
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Cycle
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicKnot
import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection

/-!
# Loops of connected crossingless diagrams

The link of an admissible layout is vertically framed. If the diagram has no crossing, its
projection is embedded; if moreover the diagram is connected, the link has one component and its
skein is the skein of a simple closed curve with its flat framing.
-/

noncomputable section

open Set Function Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F} {Λ : Layout (Fin G.numEdges)}
  {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
  {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

omit [FiniteDimensional ℝ E] in
/-- A link through the framed points of a layout is vertically framed. -/
theorem BandData.IsAdmissible.isVerticallyFramed (hΛ : G.IsAdmissible Λ l)
    (hL : L.support = G.supportSet I Λ l) : L.IsVerticallyFramed := by
  intro i t
  have h : L.band i t ∈ G.supportSet I Λ l := hL ▸ mem_iUnion.2 ⟨i, t, rfl⟩
  obtain ⟨p, -, ⟨τ, -, he⟩ | ⟨τ, -, he⟩⟩ := mem_iUnion₂.1 h <;>
    exact ⟨Λ.scale, hΛ.scale_pos, by rw [← he]; rfl⟩

variable (hG : IsBandGraph o G) (hΛ : G.IsAdmissible Λ l)
  (hl : IsState G.sideDisc l) (hL : L.support = G.supportSet I Λ l)
include hG hΛ hl hL

/-- The projection of the link of a crossingless layout is embedded. -/
theorem injective_projection_of_isCrossingless (hcl : IsCrossingless G.sidePos l)
    (i j : Fin L.numComponents) (s t : ℝ) (h : (L.curve i s).1 = (L.curve j t).1) :
    i = j ∧ ∃ m : ℤ, t = s + m := by
  obtain ⟨A, hA, hAm, hAp⟩ := hl.exists_starts
  have hrep : ∀ i t, ∃ (x : A × Bool), ∃ τ ∈ Ico (0 : ℝ) 1,
      L.band i t = G.piece I Λ l A x τ := by
    intro i t
    have hm : L.band i t ∈ ⋃ x : A × Bool, G.piece I Λ l A x '' Icc 0 1 := by
      rw [hΛ.iUnion_piece hl hA hAm hAp, ← hL]
      exact mem_iUnion.2 ⟨i, t, rfl⟩
    obtain ⟨x, τ, hτ, he⟩ := mem_iUnion.1 hm
    rcases hτ.2.lt_or_eq with h1 | rfl
    · exact ⟨x, τ, ⟨hτ.1, h1⟩, he.symm⟩
    refine ⟨G.pieceSucc l A hAp x, 0, by simp, he.symm.trans ?_⟩
    have := piece_next (I := I) (Λs := fun _ => Λ) (fun _ => hΛ) hl hG hA hAp x 0 0 (by norm_num)
    rwa [add_zero] at this
  obtain ⟨x, σ, hσ, hx⟩ := hrep i s
  obtain ⟨y, τ, hτ, hy⟩ := hrep j t
  have h' : (L.band i s).proj.1 = (L.band j t).proj.1 := h
  rw [hx, hy] at h'
  obtain ⟨rfl, rfl⟩ := hΛ.piece_fst_injective hl hG hA hAm hAp hcl hσ hτ h'
  exact L.isFramedLinkBand.injective i j s t (by rw [hx, hy])

/-- The link of a connected diagram has one component. -/
theorem numComponents_eq_one_of_isConnected [T2Space F]
    (hc : IsConnected G.sideDisc l) : L.numComponents = 1 := by
  obtain ⟨A, hA, hAm, hAp⟩ := hl.exists_starts
  have : Finite A := ((List.finite_toSet (ends l)).subset hA).to_subtype
  set succ : Equiv.Perm (A × Bool) :=
    Equiv.ofBijective (G.pieceSucc l A hAp) (bijective_pieceSucc hl hA hAp)
  have hcyc : ∀ x y, succ.SameCycle x y := by
    have hfalse : ∀ (p : A) b, succ.SameCycle (p, false) (p, b) := fun p b => by
      cases b
      · rfl
      · exact ⟨1, by simp [succ, pieceSucc]⟩
    have hstep : ∀ (n : ℕ) (p : A), succ.SameCycle (p, false)
        (⟨(fun x => partner (mate l x))^[n] p, by
          induction n with
          | zero => exact p.2
          | succ n ih => rw [iterate_succ_apply']; exact hAp _ ih⟩, false) := by
      intro n
      induction n with
      | zero => exact fun p => .refl _ _
      | succ n ih =>
        intro p
        refine (ih p).trans ⟨2, ?_⟩
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two]
        simp [succ, pieceSucc, iterate_succ_apply']
    rintro ⟨p, b⟩ ⟨q, c⟩
    obtain ⟨n, hn⟩ := hc.exists_iterate_eq hl hA hAm hAp p.2 q.2
    refine ((hfalse p b).symm.trans ((hstep n p).trans ?_)).trans (hfalse q c)
    convert Equiv.Perm.SameCycle.refl succ (q, false) using 3
  have : Nonempty (A × Bool) := by
    obtain ⟨c, hcl⟩ := List.exists_mem_of_ne_nil l hc.1
    have hce : c.1 ∈ ends l := List.mem_flatMap.2 ⟨c, hcl, by simp⟩
    by_cases h : c.1 ∈ A
    · exact ⟨⟨c.1, h⟩, false⟩
    · exact ⟨⟨mate l c.1, by_contra fun hn => h ((hAm _ hce).2 hn)⟩, false⟩
  exact (isPieceFamily (Λs := fun _ => Λ) ⟨fun _ => contDiff_const, fun _ => contDiff_const,
    fun _ => contDiff_const, fun _ => contDiff_const, contDiff_const⟩ (fun _ => hΛ) hl hG hA hAm
    hAp succ fun _ => rfl).numComponents_eq_one hcyc 0
      (hL.trans (hΛ.iUnion_piece hl hA hAm hAp).symm)

/-- The skein of a connected crossingless diagram is that of a simple closed curve with its flat
framing. -/
theorem exists_mk_eq_flatLift [T2Space F] (R : Type*) [CommRing R] (a : Rˣ)
    (hc : IsConnected G.sideDisc l) (hcl : IsCrossingless G.sidePos l) :
    ∃ γ : SimpleClosedCurve I F,
      SkeinAlgebra.mk o R a L = SkeinAlgebra.mk o R a γ.flatLift := by
  have h1 := numComponents_eq_one_of_isConnected hG hΛ hl hL hc
  obtain ⟨c, hmk⟩ := SkeinAlgebra.exists_mk_eq_prod_of_isVerticallyFramed o R a
    (hΛ.isVerticallyFramed hL) (injective_projection_of_isCrossingless hG hΛ hl hL hcl)
  refine ⟨c (Fin.cast h1.symm 0), hmk.trans ?_⟩
  rw [List.ofFn_congr h1]
  simp

omit hΛ hL in
/-- The skein of a connected crossingless diagram is the skein of a flat loop. -/
theorem exists_diagramSkein_eq_flatLift [T2Space F] (R : Type*) [CommRing R] (a : Rˣ)
    (hc : IsConnected G.sideDisc l) (hcl : IsCrossingless G.sidePos l) :
    ∃ γ : SimpleClosedCurve I F,
      diagramSkein o R a G l = SkeinAlgebra.mk o R a γ.flatLift := by
  have hr := hG.isAdmissible_rankLayout hl
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hl hr
  rw [diagramSkein_eq o R a hG hl hr hL]
  exact exists_mk_eq_flatLift hG hr hl hL R a hc hcl

omit hΛ hL in
/-- A connected crossingless diagram has one flat loop as its skein over all coefficients and at
all parameters. -/
theorem exists_forall_diagramSkein_eq_flatLift [T2Space F] (hc : IsConnected G.sideDisc l)
    (hcl : IsCrossingless G.sidePos l) :
    ∃ γ : SimpleClosedCurve I F, ∀ (R : Type*) [CommRing R] (a : Rˣ),
      diagramSkein o R a G l = SkeinAlgebra.mk o R a γ.flatLift := by
  have hr := hG.isAdmissible_rankLayout hl
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hl hr
  have h1 := numComponents_eq_one_of_isConnected hG hr hl hL hc
  obtain ⟨c, hc', hd⟩ := L.exists_simpleClosedCurves_of_isVerticallyFramed
    (hr.isVerticallyFramed hL) (injective_projection_of_isCrossingless hG hr hl hL hcl)
  refine ⟨c (Fin.cast h1.symm 0), fun R _ a => ?_⟩
  rw [diagramSkein_eq o R a hG hl hr hL,
    SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed o R a (hr.isVerticallyFramed hL) c hc' hd,
    List.ofFn_congr h1]
  simp

end Canon.Skein.BandModel
