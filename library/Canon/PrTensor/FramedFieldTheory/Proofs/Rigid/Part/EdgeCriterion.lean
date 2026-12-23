/-
Goodness of 2-morphisms of a witness marking read on their edges.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.GoodCells

/-!
# Goodness read on edges of a witness marking

When the pointings of a witness marking move along paths of edges by the images of the arrows of
the paths, a 2-morphism is good for the pointings of its sides exactly when an edge in its
component is good for the pointings of the faces.

* `BraidedDualizability.RigidField.IsWitnessMarking.exists_edge_isGood_iff`: the criterion.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}
  {W : SimplicialObject (SimplicialObject SSet.{u + 1})}
  {σ : W _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)} {hW : IsMarked σ}
  {Φ : W ⟶ pinned ((A.obj (1 : ℕ)).cells 1)}
  {hΦ : ∀ x : levelPoint W 0, markOf (pinnedMark _) (mapPoint Φ x) =
    endMark P hP R (markOf σ x)}
  {mark : ∀ a : ℕ, levelPoint W a → markedRow P hP R hA a}
  (H : IsWitnessMarking hA σ Φ mark)

/-- **A 2-morphism is good exactly when an edge in its component is.** -/
theorem IsWitnessMarking.exists_edge_isGood_iff
    (hpath : ∀ {a b : MarkedBicat hW} (f₀ f₁ : a ⟶ b) (φ : f₀ ⟶ f₁)
      (R' : (Δ[1] : SSet.{u + 1}) ⟶ (W _⦋1⦌) _⦋0⦌),
      intervalVertex 0 ≫ R' = SSet.const f₀.edge → intervalVertex 1 ≫ R' = SSet.const f₁.edge →
      HoPoint.arrow φ = (pathArrow R').map (constMap (W _⦋1⦌)) →
      H.pointing (hΦ := hΦ) f₁ = H.pointing (hΦ := hΦ) f₀ ≫
        markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ φ)
    {a b : MarkedBicat hW} {f g : a ⟶ b} (η : f ⟶ g) :
    ∃ (c : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌) (s t : a ⟶ b) (μ : s ⟶ t),
      SSet.π₀.mk c = (HoPoint.arrow η).edgeClass ∧ HoPoint.arrow μ = HoArrow.ofEdge c ∧
        (IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) f)
            (H.pointing (hΦ := hΦ) g)
            (markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ η) ↔
          IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) s)
            (H.pointing (hΦ := hΦ) t)
            (markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ μ)) := by
  obtain ⟨c, ⟨s₀⟩, ⟨t₀⟩, hs, ht, v, w, P₁, Q₁, hP₀, hP₁, hQ₀, hQ₁, hv, hw, _, _, hc, h⟩ :=
    FFT.exists_edge_conj_paths (hZ := hW.isPinned.segal 1) (p := f.point) (q := g.point) η
  let s : MarkedArr hW a b := ⟨s₀, (markOf_eq_of_cell (h := hW) v).1.trans f.start_eq,
    (markOf_eq_of_cell (h := hW) v).2.trans f.end_eq⟩
  let t : MarkedArr hW a b := ⟨t₀, (markOf_eq_of_cell (h := hW) w).1.trans g.start_eq,
    (markOf_eq_of_cell (h := hW) w).2.trans g.end_eq⟩
  let μ : (s : a ⟶ b) ⟶ t := HoPoint.edgeHom c hs ht
  let I : (s : a ⟶ b) ≅ f := isoOfCell (f := s) (asIso v)
  let J : (t : a ⟶ b) ≅ g := isoOfCell (f := t) (asIso w)
  refine ⟨c, s, t, μ, hc, HoPoint.arrow_edgeHom c hs ht, ?_⟩
  let G := (witnessMap hW Φ hΦ).pseudofunctor
  refine isGood_iff_of_conj (G.map₂Iso I) (G.map₂Iso J) (hpath s f I.hom P₁ hP₀ hP₁ hv)
    (hpath t g J.hom Q₁ hQ₀ hQ₁ hw) ?_
  have h' : I.hom ≫ η = μ ≫ J.hom := h
  exact (G.map₂_comp I.hom η).symm.trans ((congrArg G.map₂ h').trans (G.map₂_comp μ J.hom))

end BraidedDualizability.RigidField

end
