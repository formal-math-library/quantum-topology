/-
Few classes of curves can be made pairwise disjoint.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.PantsFamily
import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers

/-!
# The number of pairwise disjointable curves

Curves of a closed surface of genus `g`, none null-homotopic and no two homotopic up to
direction, any two of which are disjoint after homotopies, are finitely many, at most
`max 1 (3 g - 3)`: they are homotopic to disjoint curves of which none bounds a disc and no two
cobound an annulus.

## Main results

* `NormalSurfaces.Conjugacy.card_le_of_disjointable`: the bound.
-/

noncomputable section

open Set Function Topology Canon Surface
open scoped Manifold ContDiff

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

omit [CompactSpace F] [ConnectedSpace F] in
/-- Disjoint curves that cobound an annulus are homotopic up to direction. -/
theorem isHomotopicTo_of_coboundAnnulus (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : ¬ a.BoundsDisc) (hb : ¬ b.BoundsDisc)
    (hab : Disjoint a.range b.range) (h : a.CoboundAnnulus b) : a.IsHomotopicTo b := by
  let P : SimpleDiagram (𝓡 2) F :=
    { numComponents := 2
      component := ![a, b]
      disjoint := fun i j hij => by
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | exact hab
          | exact hab.symm
      not_boundsDisc := fun i => by fin_cases i <;> assumption }
  obtain ⟨H, hH, hH0, hH1⟩ :=
    P.ambientIsotopic_of_coboundAnnulus o (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by simp [P]) h
  exact exists_sign_loopHomotopic_of_isotopicB a.contMDiff_toFun.continuous a.periodic
    a.injective_mod b.contMDiff_toFun.continuous b.periodic b.injective_mod
    (show IsotopicB a.range b.range by
      simpa [P] using hH1 ▸ isotopicB_image_of_family hH hH0 (P.component 0).range)

/-- **Pairwise disjointable classes are few.** -/
theorem card_le_of_disjointable (o : ManifoldOrientation (𝓡 2) F) {g : ℕ}
    (hχ : HasEulerChar F (2 - 2 * (g : ℤ))) {n : ℕ} (c : Fin n → SimpleClosedCurve (𝓡 2) F)
    (hc : ∀ i z, ¬ LoopHomotopic (c i).toFun fun _ => z)
    (hne : Pairwise fun i j => ¬ (c i).IsHomotopicTo (c j))
    (hdis : Pairwise fun i j => ∃ x y : SimpleClosedCurve (𝓡 2) F, x.IsHomotopicTo (c i) ∧
      y.IsHomotopicTo (c j) ∧ Disjoint x.range y.range) :
    n ≤ max 1 (3 * g - 3) := by
  obtain ⟨d, hdc, hd⟩ := SimpleClosedCurve.exists_disjoint_of_homotopicTo o c hc
  have hnd : ∀ i, ¬ (d i).BoundsDisc := fun i hb => by
    obtain ⟨z, hz⟩ := Surface.BoundsDisk.exists_loopHomotopic_const
      (show BoundsDisk (d i).range from hb) (d i).contMDiff_toFun.continuous (d i).periodic
      fun t => mem_range_self t
    exact (hdc i).not_null (hc i) z hz
  have hpair : Pairwise fun i j => Disjoint (d i).range (d j).range := fun i j hij => by
    obtain ⟨x, y, hx, hy, hxy⟩ := hdis hij
    exact hd i j hij x y hx hy hxy
  have := (SimpleDiagram.finite_of_pairwise o hχ d hnd hpair fun i j hij h => hne hij
    ((hdc i).symm.trans ((isHomotopicTo_of_coboundAnnulus o (hnd i) (hnd j) (hpair hij) h).trans
      (hdc j)))).2
  simpa using this

end NormalSurfaces.Conjugacy

end
