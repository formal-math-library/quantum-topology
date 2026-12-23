/-
The law of the braiding on a surface cut through its three arcs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidPantsValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.BraidBands

/-!
# The law of the braiding on a cut surface

On a surface of the standard pair of pants cut through the three arcs of the braiding, take the
six paths of `ShortProofs.TuraevViroExtended.IsBraidOrdered.exists_braidPaths`.  The tree values
of the bands along the two spines of two arcs, read from the outer circle, differ by the braiding.

## Main results

* `ShortProofs.TuraevViroExtended.IsBraidTurns.pantsLegs_eq_comp_braiding_closure`: **the law.**
-/

open Function Set BordismB TuraevViro TuraevViro.Surfaces
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet TreeShape
open _root_.TuraevViro.Excision (leftDualColours)

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}
  {κ : Type} {q : κ → (circle.sum (circle.sum circle).reverse).carrier}
  {γ : Fin 3 → ℝ → W.bendIn.carrier} {n : ℕ}
  {U : SurfaceTriangulation false W.bendIn q}
  {φ : Fin (3 * (n + 1)) → Fin U.triangulation.numVertices}
  {v : Fin 3 → ℕ → Fin U.triangulation.numVertices}

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {P : Fin 6 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
  {Y : κ → Center C} {R₀ R₂ κ₀ κ₂ : Type} [Finite R₀] [Finite R₂] [Fintype κ₀] [Fintype κ₂]
  {S₀ : BandShape C R₀ κ₀} {S₂ : BandShape C R₂ κ₂}
  {j₀ : R₀ → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
  {j₂ : R₂ → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
  {disc₀ : κ₀ → U.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕ κ}
  {disc₂ : κ₂ → U.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕ κ}
  {pair₀ : R₀ → R₀} {pair₂ : R₂ → R₂} {root₀ b₀ : R₀} {root₂ b₂ : R₂}
  {A₁ A₂ CL CR CU : List R₀} {A₁' A₂' CL' CR' CU' : List R₂}
  {d₀ d₁ d₂ : κ₀} {c₀ c₁ c₂ : κ₂}

/-- **The law of the braiding on the surface.**  The tree values of a band along the arcs `1`,
`2` and of one along the arcs `0`, `1`, both read from the outer circle, differ by the braiding
of the colours of the inner circles. -/
theorem IsBraidTurns.pantsLegs_eq_comp_braiding_closure
    (hturns : IsBraidTurns U.closure.toMap (spineEdges U φ v Finset.univ) P)
    (hN : 2 < n + 1) (h : IsStandardPants W ι) (e : κ ≃ Fin 3)
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t))
    (hends : ∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
      γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0))
    (hcut : IsCutThrough U pantsLoops γ (n + 1) φ v)
    (hY : ∀ i a, U.closure.toMap.face (P i a) ∈ range Sum.inl)
    (hY' : ∀ i a, U.closure.toMap.face (U.closure.toMap.flip (P i a)) ∈ range Sum.inl ↔ 3 ≤ i)
    (hbase : ∀ x, U.closure.toMap.vert (U.closure.base.1 (Sum.inr x)) =
      U.closure.toMap.vert (P ((e x).castLE (by omega)) 0))
    (hspine : ∀ (A : Finset (Fin 3)) (c : Fin 6), A = {0, 1} ∧ c = 5 ∨ A = {1, 2} ∧ c = 3 →
      ∀ d, U.closure.toMap.edge d ∈ spineEdges U φ v A ↔
        ∃ i, i ≠ c ∧ ∃ a, d = P i a ∨ d = U.closure.toMap.flip (P i a))
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
    (h₀ : IsBandIn S₀ U.closure.toMap U.closure.orientation U.closure.base (U.closure.colours Y)
      (spineEdges U φ v {1, 2}) j₀ disc₀)
    (hs₀ : h₀.cutRim.IsCutSphere k C U.closure.orientation U.closure.base)
    (hR₀ : IsPantsRim S₀ pair₀ root₀ A₁ A₂ CL CR CU d₂ d₁ d₀)
    (hpaths₀ : [A₁, A₂, CL, CR, CU].map (List.map j₀) =
      ([5, 4, 2, 1, 0] : List (Fin 6)).map fun i => List.ofFn (P i))
    (hpair₀ : ∀ b, pair₀ b ≠ b → U.closure.toMap.flip (j₀ b) = j₀ (pair₀ b))
    (hpair₀' : ∀ b, pair₀ b = b →
      U.closure.colours Y (U.closure.toMap.face (U.closure.toMap.flip (j₀ b))) ≠ none)
    (hb₀ : CU.head? = some b₀)
    (h₂ : IsBandIn S₂ U.closure.toMap U.closure.orientation U.closure.base (U.closure.colours Y)
      (spineEdges U φ v {0, 1}) j₂ disc₂)
    (hs₂ : h₂.cutRim.IsCutSphere k C U.closure.orientation U.closure.base)
    (hR₂ : IsPantsRim S₂ pair₂ root₂ A₁' A₂' CL' CR' CU' c₁ c₂ c₀)
    (hpaths₂ : [A₁', A₂', CL', CR', CU'].map (List.map j₂) =
      ([4, 3, 1, 2, 0] : List (Fin 6)).map fun i => List.ofFn (P i))
    (hpair₂ : ∀ b, pair₂ b ≠ b → U.closure.toMap.flip (j₂ b) = j₂ (pair₂ b))
    (hpair₂' : ∀ b, pair₂ b = b →
      U.closure.colours Y (U.closure.toMap.face (U.closure.toMap.flip (j₂ b))) ≠ none)
    (hb₂ : CU'.head? = some b₂)
    {x : extendedStateSpace k C U.closure.toMap U.closure.orientation U.closure.base
      (U.closure.colours Y)}
    (hx : x ∈ LinearMap.range (U.closure.projector k Y r)) :
    let z₀ : κ₀ → Center C := fun i => treeColour (leftDualColours (fun i => some (S₀.colour i)) i)
    let z : κ₂ → Center C := fun i => treeColour (leftDualColours (fun i => some (S₂.colour i)) i)
    let B₀ := z₀ d₀ ⊗ ((z₀ d₂ ⊗ 𝟙_ (Center C)) ⊗ ((z₀ d₁ ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ (Center C)))
    let B₂ := z c₀ ⊗ ((z c₁ ⊗ 𝟙_ (Center C)) ⊗ ((z c₂ ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ (Center C)))
    ∀ (f₀ : 𝟙_ C ⟶ B₀.1) (f₂ : 𝟙_ C ⟶ B₂.1),
      IsBandTreeValue k r w S₀ pair₀ b₀ (rimSign pair₀ [A₁, A₂])
          (rimSides S₀ [A₁, A₂] [d₂, d₁, d₀]) (leaf (spike (leaf nil) (spike (leaf nil) nil)))
          (fun g θ => h₀.bandFunctional hs₀ g θ r.1 w x) B₀ f₀ →
      IsBandTreeValue k r w S₂ pair₂ b₂ (rimSign pair₂ [A₁', A₂'])
          (rimSides S₂ [A₁', A₂'] [c₁, c₂, c₀]) (leaf (spike (leaf nil) (spike (leaf nil) nil)))
          (fun g θ => h₂.bandFunctional hs₂ g θ r.1 w x) B₂ f₂ →
      ∃ (e₀ : z₀ d₀ = z c₀) (e₁ : z₀ d₁ = z c₁) (e₂ : z₀ d₂ = z c₂),
        ∀ {Y' L R : Center C} (a : z c₀ ⟶ Y') (b : z c₁ ⟶ L) (c : z c₂ ⟶ R),
          f₂ ≫ (pantsLegs a b c).f =
            (f₀ ≫ (pantsLegs (eqToHom e₀ ≫ a) (eqToHom e₂ ≫ c) (eqToHom e₁ ≫ b)).f) ≫
              (Y' ◁ (β_ R L).hom).f := by
  have hap := isApart_braid h hγ hends n.succ_pos hcut
  obtain ⟨-, hs01⟩ := isSphereSpine_braid h e hγ hends hN hcut (A := {0, 1}) (Or.inl rfl)
  have hsub : spineEdges U φ v ({0, 1} : Finset (Fin 3)) ⊆ spineEdges U φ v Finset.univ :=
    fun _ ⟨d, hd, h'⟩ => ⟨d, hd, h'.imp id fun ⟨i, _, h''⟩ => ⟨i, Finset.mem_univ _, h''⟩⟩
  have hnone : ∀ f, U.closure.colours Y f = none ↔ f ∈ range Sum.inl := fun f => by
    rw [← setOf_colours_eq_none U.closure Y]
    rfl
  let step : Fin U.triangulation.numVertices → Fin U.triangulation.numVertices → Prop :=
    fun a b => ∃ d, U.closure.toMap.edge d ∈ spineEdges U φ v Finset.univ ∧
      U.closure.toMap.vert d = a ∧ U.closure.toMap.vert (U.closure.toMap.flip d) = b
  have : Std.Symm step := ⟨fun a b ⟨d, hd, ha, hb⟩ =>
    ⟨U.closure.toMap.flip d, by rwa [U.closure.toMap.edge_flip_eq], hb, by
      rwa [U.closure.toMap.flip_flip]⟩⟩
  -- every vertex is joined to the spine of two arcs
  have hdown : ∀ a, a ≤ n + 1 → Relation.ReflTransGen step (v 2 0) (v 2 a) := fun a => by
    induction a with
    | zero => exact fun _ => .refl
    | succ a ih =>
      intro ha
      obtain ⟨d, hd⟩ := hcut.exists_arc_dart 2 (show a < n + 1 by omega)
      exact (ih (by omega)).tail ⟨d,
        edge_mem_spineEdges.2 (Or.inr ⟨2, Finset.mem_univ _, a, by omega, Or.inl hd⟩),
        congrArg Prod.fst hd, congrArg Prod.snd hd⟩
  have hto : ∀ x, OnSpine U.closure.toMap (spineEdges U φ v Finset.univ) x →
      ∃ y, OnSpine U.closure.toMap (spineEdges U φ v {0, 1}) y ∧
        Relation.ReflTransGen step y x := fun x hx => by
    rcases (hcut.onSpine_iff hap hN x).1 hx with hm | ⟨i, -, a, ha0, ha, rfl⟩
    · exact ⟨x, (hcut.onSpine_iff hap hN x).2 (Or.inl hm), .refl⟩
    by_cases hi : i = 2
    · subst hi
      exact ⟨v 2 0, (hcut.onSpine_iff hap hN _).2 (Or.inl ⟨_, (hap.start 2 n.succ_pos).symm⟩),
        hdown a ha.le⟩
    · exact ⟨v i a, (hcut.onSpine_iff hap hN _).2 (Or.inr ⟨i, by revert hi; fin_cases i <;> simp,
        a, ha0, ha, rfl⟩), .refl⟩
  refine hturns.pantsLegs_eq_comp_braiding (by omega) hdim r w hr hw ?_ (fun d hd => ?_)
    hs01.component_eq hs01.eulerChar (fun a b ha hb => ?_) (fun f hf => ?_)
    (fun i a => (hnone _).2 (hY i a)) (fun i a => (hnone _).trans (hY' i a))
    (hspine {1, 2} 3 (Or.inr ⟨rfl, rfl⟩)) (hspine {0, 1} 5 (Or.inl ⟨rfl, rfl⟩))
    h₀ hs₀ hR₀ hpaths₀ hpair₀ hpair₀' hb₀ h₂ hs₂ hR₂ hpaths₂ hpair₂ hpair₂' hb₂ hx
  · rw [setOf_colours_eq_none]
    exact hcut.isFullSpine hap hN
  · exact (hnone _).2 (hs01.face_mem d fun hd' => hd (hsub hd'))
  · obtain ⟨a', ha', hax⟩ := hto a ha
    obtain ⟨b', hb', hbx⟩ := hto b hb
    exact (((symm (r := Relation.ReflTransGen step) hax).trans
      (Relation.ReflTransGen.mono (fun _ _ ⟨d, hd, h'⟩ => ⟨d, hsub hd, h'⟩) _ _
        (hs01.joined a' b' ha' hb'))).trans hbx)
  · rcases f with t | i
    · exact absurd ((hnone _).2 (mem_range_self t)) hf
    · exact ⟨_, (e i).2, hbase i⟩

end ShortProofs.TuraevViroExtended

end
