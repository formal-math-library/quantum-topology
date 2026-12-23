/-
The values of pants on a surface cut through the arcs of the braiding.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.BraidBands
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceSpines

/-!
# The values of pants on a cut surface

On a standard pair of pants cut through the circles and the arcs of the braiding, the band along
the circles and the arcs `0`, `1` reads a state as a morphism of the centre from the unit to the
colours of the outer, the first and the second circle: the values of pants.

## Main results

* `ShortProofs.TuraevViroExtended.IsBraidOrdered.exists_pantsValue`: **the values.**
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StringNet
open Function Set BordismB TuraevViro TuraevViro.Surfaces ShortProofs.TuraevViroExtended
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ} {κ : Type} [Fintype κ]
  {q : κ → (circle.sum (circle.sum circle).reverse).carrier}
  {γ : Fin 3 → ℝ → W.bendIn.carrier} {n : ℕ} {hN : 2 < n + 1}
  {U : SurfaceTriangulation false W.bendIn q}
  {φ : Fin (3 * (n + 1)) → Fin U.triangulation.numVertices}
  {v : Fin 3 → ℕ → Fin U.triangulation.numVertices}
  {z : Fin U.triangulation.numVertices → ℂ}
  {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Classical in
/-- **The values of pants.**  For the paths of all three arcs and any colours, the band along the
circles and the arcs `0`, `1` gives values of pants along the paths `4, 3, 1, 2, 0`, carried to
colours isomorphic to those of the circles `0`, `1`, `2`. -/
theorem IsBraidOrdered.exists_pantsValue (hord : IsBraidOrdered z hN φ v)
    (h : IsStandardPants W ι) (e : κ ≃ Fin 3) (hq : ∀ x, q x = pantsLoops (e x) 0)
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t))
    (hends : ∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
      γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0))
    (hcut : IsCutThrough U pantsLoops γ (n + 1) φ v) (hstr : IsStraight U.triangulation z)
    (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![a, b, c] ↔ 0 < area z a b c))
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {w : k} (hw : w ≠ 0) :
    ∃ P : Fin 6 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (∀ a, (P 0 a).1 = (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))) ∧
        (P 1 a).1 = (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))) ∧
        (P 2 a).1 = (φ (finProdFinEquiv (2, stepSucc a.rev)), φ (finProdFinEquiv (2, a.rev))) ∧
        (P 3 a).1 = (v 0 a, v 0 (a + 1)) ∧ (P 4 a).1 = (v 1 a, v 1 (a + 1)) ∧
        (P 5 a).1 = (v 2 a, v 2 (a + 1))) ∧
      IsBraidTurns U.closure.toMap (spineEdges U φ v Finset.univ) P ∧
      (∀ i a, U.closure.toMap.face (P i a) ∈ range Sum.inl) ∧
      (∀ i a, U.closure.toMap.face (U.closure.toMap.flip (P i a)) ∈ range Sum.inl ↔ 3 ≤ i) ∧
      (∀ x, U.closure.toMap.vert (U.closure.base.1 (Sum.inr x)) =
        U.closure.toMap.vert (P ((e x).castLE (by omega)) 0)) ∧
      ∀ (Y : κ → Center C) {y L R : DrinfeldCenter C} (a : (Y (e.symm 0) : DrinfeldCenter C) ≅ y)
        (b : (Y (e.symm 1) : DrinfeldCenter C) ≅ L) (c : (Y (e.symm 2) : DrinfeldCenter C) ≅ R),
        ∃ Φ : LinearMap.range (U.closure.projector k Y r) ≃ₗ[k]
            (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ (L ⊗ R)),
          IsPantsValue r w U.closure Y (spineEdges U φ v {0, 1})
            (fun i => P (![4, 3, 1, 2, 0] i)) (e.symm 0) (e.symm 1) (e.symm 2) a b c
            Φ.toLinearMap := by
  have hap := isApart_braid h hγ hends n.succ_pos hcut
  obtain ⟨hfull, hs⟩ := isSphereSpine_braid h e hγ hends hN hcut (A := {0, 1}) (Or.inl rfl)
  obtain ⟨P, hP', hT, hY, hY', hbase, -, hrim⟩ :=
    hord.exists_pantsRim hcut hap hstr hP e hq (C := C)
  refine ⟨P, hP', hT, hY, hY', hbase, fun Y {y L R} a b c => ?_⟩
  obtain ⟨Rm, _, Sh, j, hband, hsv⟩ := exists_isBandIn_of_spine U.closure k hdim hs Y
  obtain ⟨pair, root, A₁, A₂, CL, CR, CU, cL, cR, cU, hR, hpaths, hpair, hpair', hv, hL, hRt,
      hU⟩ := hrim {0, 1} 5 _ (Or.inl ⟨rfl, rfl, rfl⟩) hband
  obtain rfl : cL = e.symm 1 := (e.eq_symm_apply).2 (Fin.castLE_injective _ hL)
  obtain rfl : cR = e.symm 2 := (e.eq_symm_apply).2 (Fin.castLE_injective _ hRt)
  obtain rfl : cU = e.symm 0 := (e.eq_symm_apply).2 (Fin.castLE_injective _ hU)
  rw [← setOf_colours_eq_none U.closure Y] at hfull
  exact hband.exists_isPantsValue hdim hsv hfull hs.component_eq hs.eulerChar hs.joined hv hpair
    hpair' hw hR (hpaths.trans (by simp [List.ofFn_succ]))

end ShortProofs.TuraevViroExtended

end
