import Canon.Other.Proofs.Lemmas.Skein.BandModel.ConnectedLoop
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Rules
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.FiniteType
import Canon.Other.Proofs.Lemmas.Skein.Center.FiniteOverCenterSurface
import Canon.Other.Proofs.Lemmas.Skein.Layers.CurveSpan
import Canon.Other.Proofs.Lemmas.Skein.Layers.GraphBesidePoint

/-!
# The skein algebra of a connected surface of finite type as a chord calculus

Rules whose diagrams generate span, as the skein of two diagrams is that of their juxtaposition.
Where every band graph obeys the rules of the chord calculus, a connected surface of finite type
without boundary has rules of finitely many bands whose diagrams span its skein algebra and whose
connected simple diagrams are simple closed curves, so at a root of unity the skein algebra is
affine and finite over its centre.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

namespace ChordCalculus.Rules

variable {β R K : Type*} [CommRing R] [Ring K] [Algebra R K] (C : Rules β R K)

/-- Diagrams that generate the algebra span it. -/
theorem span_eq_top_of_adjoin_eq_top
    (h : Algebra.adjoin R (C.val '' {l | IsState C.disc l}) = ⊤) :
    Submodule.span R (C.val '' {l | IsState C.disc l}) = ⊤ := by
  rw [eq_top_iff, ← Algebra.top_toSubmodule, ← h, Algebra.adjoin_eq_span]
  refine Submodule.span_le.2 fun x hx => ?_
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact Submodule.subset_span hx
  | one =>
    exact Submodule.subset_span ⟨[], ⟨List.nodup_nil, by simp, by simp⟩, C.val_nil⟩
  | mul x y _ _ hx hy =>
    have key := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at key
    refine Submodule.span_le.2 ?_ key
    rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    obtain ⟨n, hn, ⟨u, hu⟩, -⟩ := C.exists_mul hl hm
    refine (Submodule.smul_mem_iff_of_isUnit _ u.isUnit).1 ?_
    rw [← hu]
    exact Submodule.subset_span ⟨n, hn, rfl⟩

end ChordCalculus.Rules

namespace Skein.BandModel

open ChordCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [ConnectedSpace F]

/-- A connected surface of finite type has a band graph whose diagrams generate the skein algebra
for all coefficients and parameters. -/
theorem exists_bandGraph_adjoin_eq_top (hF : IsFiniteTypeSurface I F)
    (o : ManifoldOrientation I F) :
    ∃ G : BandData F, IsBandGraph o G ∧ ∀ (R : Type*) [CommRing R] (A : Rˣ),
      Algebra.adjoin R (diagramSkein o R A G '' {l | IsState G.sideDisc l}) = ⊤ := by
  obtain ⟨G, e, q, above, c, hG, hq, hcar⟩ := exists_bandGraph_carriesLoops_avoiding hF o
  exact ⟨G, hG, fun R _ A => adjoin_diagramSkein_eq_top o R A hF.1 hG hq hcar⟩

variable {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}

/-- Where band graphs obey the rules of the chord calculus, the skein algebra of a connected surface
of finite type has rules of finitely many bands whose diagrams span it and whose connected simple
diagrams are simple closed curves. -/
theorem exists_rules_span_eq_top (hF : IsFiniteTypeSurface I F)
    (hrules : ∀ G : BandData F, IsBandGraph o G →
      ∃ C : Rules (Fin G.numEdges) R (SkeinAlgebra o R A),
        C.pos = G.sidePos ∧ C.disc = G.sideDisc ∧ C.val = diagramSkein o R A G) :
    ∃ (n : ℕ) (C : Rules (Fin n) R (SkeinAlgebra o R A)),
      Submodule.span R (C.val '' {l | IsState C.disc l}) = ⊤ ∧
      ∀ l, IsState C.disc l → IsCrossingless C.pos l → ¬HasTurn l → IsConnected C.disc l →
        ∃ γ : SimpleClosedCurve I F, UnitMultiple R (C.val l) (γ.skein o R A) := by
  obtain ⟨G, hG, htop⟩ := exists_bandGraph_adjoin_eq_top hF o
  obtain ⟨C, hpos, hdisc, hval⟩ := hrules G hG
  refine ⟨_, C, C.span_eq_top_of_adjoin_eq_top (by rw [hval, hdisc]; exact htop R A), ?_⟩
  rw [hpos, hdisc, hval]
  intro l hl hcl _ hc
  obtain ⟨γ, hγ⟩ := exists_forall_diagramSkein_eq_flatLift hG hl hc hcl
  exact ⟨γ, unitMultiple_of_eq R (hγ R A)⟩

/-- Where band graphs obey the rules of the chord calculus, the skein algebra of a connected surface
of finite type is finitely generated. -/
theorem finiteType_of_rules (hF : IsFiniteTypeSurface I F)
    (hrules : ∀ G : BandData F, IsBandGraph o G →
      ∃ C : Rules (Fin G.numEdges) R (SkeinAlgebra o R A),
        C.pos = G.sidePos ∧ C.disc = G.sideDisc ∧ C.val = diagramSkein o R A G) :
    Algebra.FiniteType R (SkeinAlgebra o R A) := by
  obtain ⟨n, C, hspan, -⟩ := exists_rules_span_eq_top hF hrules
  exact C.finiteType
      (top_le_iff.1 fun x _ => Algebra.span_le_adjoin R _ (hspan ▸ Submodule.mem_top))

/-- Where band graphs obey the rules of the chord calculus, at a root of unity the skein algebra of
a connected surface of finite type is finite over its centre. -/
theorem moduleFinite_center_of_bandGraph_rules {ζ : ℂˣ} (hζ : IsOfFinOrder ζ)
    (hF : IsFiniteTypeSurface I F)
    (hrules : ∀ G : BandData F, IsBandGraph o G →
      ∃ C : Rules (Fin G.numEdges) ℂ (SkeinAlgebra o ℂ ζ),
        C.pos = G.sidePos ∧ C.disc = G.sideDisc ∧ C.val = diagramSkein o ℂ ζ G) :
    Module.Finite (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)) (SkeinAlgebra o ℂ ζ) := by
  obtain ⟨n, C, hspan, hloop⟩ := exists_rules_span_eq_top hF hrules
  exact SkeinAlgebra.moduleFinite_center_of_rules hF.1 hζ hspan hloop

end Skein.BandModel

end Canon
