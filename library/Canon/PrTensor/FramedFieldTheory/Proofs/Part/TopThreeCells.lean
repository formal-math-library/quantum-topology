/-
Adjoints of the 3-cells of a part of a 4-fold space.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Zigzags
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.Lemmas.BraidedDualizability.AdjointAlongBase
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.AdjointLift
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.HomSpaceCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedFaithful
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.TopCells
import Canon.PrTensor.Presentation

/-!
# Adjoints of the 3-cells of a part of a 4-fold space

Let `φ : X' ⟶ X` be levelwise inclusions of path components, `X'` a 4-fold Segal space, the
spaces of arrows between arrows of `X` complete, and let the part contain a cell as soon as it
contains its restrictions with last index `0`. Then these spaces of `X'` are parts of those of
`X` with nothing asked of 4-cells, so the 3-cells of `X'` have adjoints once those of the part
have adjoints in the spaces of `X` lying in the part.

## Main results

* `BraidedDualizability.FramedPart.mem_range_homSpaceMap`,
  `mem_range_nestedMap`: cells of spaces of arrows in the part.
* `BraidedDualizability.FramedPart.mem_range_of_edges`: strings of arrows in the part.
* `BraidedDualizability.FramedPart.admitsAdjointCells_homSpace_homSpace_of_componentInclusion`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open TensorCat.TCPresentation (homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.FramedPart

section Strings

variable {Z Z' : SimplicialObject SSet.{u}} {χ : Z' ⟶ Z}

/-- A string of two pieces lies in a part which is a Segal space when the pieces do. -/
theorem mem_range_of_halves (hχ : ∀ l, IsComponentInclusion (χ.app l)) (hZ : IsSegalSpace Z)
    (hZ' : IsSegalSpace Z') (p q : ℕ) (z : (Z _⦋p + q⦌) _⦋0⦌)
    (hp : (Z.map (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op).app (op ⦋0⦌) z ∈
      Set.range ((χ.app (op ⦋p⦌)).app (op ⦋0⦌)))
    (hq : (Z.map (SimplexCategory.subinterval (n := p + q) p q le_rfl).op).app (op ⦋0⦌) z ∈
      Set.range ((χ.app (op ⦋q⦌)).app (op ⦋0⦌))) :
    z ∈ Set.range ((χ.app (op ⦋p + q⦌)).app (op ⦋0⦌)) := by
  have := hZ.1 (p + q); have := hZ.1 p; have := hZ.1 q; have := hZ.1 0
  have := hZ'.1 (p + q); have := hZ'.1 p; have := hZ'.1 q; have := hZ'.1 0
  let f := Z.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op
  let g := Z.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op
  let f' := Z'.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op
  let g' := Z'.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op
  let L := hoPullback.lift (f := f) (g := g) (hZ.2 p q).w
  let L' := hoPullback.lift (f := f') (g := g') (hZ'.2 p q).w
  let i := hoPullback.map (χ.app (op ⦋p⦌)) (χ.app (op ⦋q⦌)) (χ.app (op ⦋0⦌))
    (f := f') (g := g') (f' := f) (g' := g) (χ.naturality _) (χ.naturality _)
  have hL : L' ≫ i = χ.app (op ⦋p + q⦌) ≫ L := by
    simp only [L, L', i, hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (χ.naturality _) (χ.naturality _)
  obtain ⟨t, ht⟩ : ∃ t, i.app (op ⦋0⦌) t = L.app (op ⦋0⦌) z := by
    obtain ⟨ψ, hψ⟩ := (hχ (op ⦋p⦌)).exists_lift_hoPullback (hχ (op ⦋q⦌)) (hχ (op ⦋0⦌))
      (f' := f') (g' := g') (χ.naturality _) (χ.naturality _)
      (SSet.yonedaEquiv.symm (L.app (op ⦋0⦌) z))
      (fun s => by
        rw [symm_comp_eq_const, const_app_vertex]
        exact (congrArg (fun k : Z _⦋p + q⦌ ⟶ Z _⦋p⦌ => k.app (op ⦋0⦌) z)
          (hoPullback.lift_fst _)).symm ▸ hp)
      (fun s => by
        rw [symm_comp_eq_const, const_app_vertex]
        exact (congrArg (fun k : Z _⦋p + q⦌ ⟶ Z _⦋q⦌ => k.app (op ⦋0⦌) z)
          (hoPullback.lift_snd _)).symm ▸ hq)
    exact ⟨SSet.yonedaEquiv ψ, (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hψ).trans (Equiv.apply_symm_apply _ _))⟩
  obtain ⟨c, hc⟩ := (hZ'.2 p q).isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.π₀.mk t)
  obtain ⟨w, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  have := kanComplex_hoPullback f g
  refine ((hχ _).mem_range_of_π₀_eq ((hZ.2 p q).isWeakEquivalence_lift.bijective_mapπ₀.1
    (a₁ := SSet.π₀.mk z) (a₂ := SSet.π₀.mk ((χ.app (op ⦋p + q⦌)).app (op ⦋0⦌) w)) ?_)).2 ⟨w, rfl⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine (congrArg SSet.π₀.mk ht.symm).trans ((π₀_mk_app_eq i hc.symm).trans ?_)
  exact congrArg SSet.π₀.mk (congrArg (fun k : Z' _⦋p + q⦌ ⟶ _ => k.app (op ⦋0⦌) w) hL)

/-- A string of arrows lies in a part which is a Segal space when the arrows do. -/
theorem mem_range_of_edges (hχ : ∀ l, IsComponentInclusion (χ.app l)) (hZ : IsSegalSpace Z)
    (hZ' : IsSegalSpace Z') (n : ℕ) (z : (Z _⦋n + 1⦌) _⦋0⦌)
    (h : ∀ i : Fin (n + 1), (Z.map (SimplexCategory.mkOfLe i.castSucc (i.castSucc ⊔ i.succ)
      le_sup_left).op).app (op ⦋0⦌) z ∈ Set.range ((χ.app (op ⦋1⦌)).app (op ⦋0⦌))) :
    z ∈ Set.range ((χ.app (op ⦋n + 1⦌)).app (op ⦋0⦌)) := by
  induction n with
  | zero =>
    have e : SimplexCategory.mkOfLe (n := 1) (0 : Fin 1).castSucc
        ((0 : Fin 1).castSucc ⊔ (0 : Fin 1).succ) le_sup_left = 𝟙 _ := by decide
    have := h 0
    rwa [e, op_id, CategoryTheory.Functor.map_id] at this
  | succ n ih =>
    refine mem_range_of_halves hχ hZ hZ' (n + 1) 1 z (ih _ fun i => ?_) ?_
    · rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp]
      convert h i.castSucc using 4
      congr 1
      ext t : 3
      fin_cases t <;>
        simp [SimplexCategory.subinterval, SimplexCategory.mkOfLe, Fin.ext_iff, Fin.le_def]
    · convert h (Fin.last (n + 1)) using 4
      congr 1
      ext t : 3
      fin_cases t
      · simp [SimplexCategory.subinterval, SimplexCategory.mkOfLe, Fin.ext_iff]
        exact Nat.zero_add _
      · simp [SimplexCategory.subinterval, SimplexCategory.mkOfLe, Fin.ext_iff, Fin.le_def]
        exact Nat.add_comm _ _

end Strings

/-- Adjoints of the 1-morphisms of a part which is a Segal space in the first direction, with
nothing asked of the second direction beyond the vertices. -/
theorem admitsAdjointCells_of_componentInclusion_of_vertices
    {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {ψ : Y' ⟶ Y}
    (hψ : ∀ a b, IsComponentInclusion ((ψ.app a).app b))
    (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b)) (hc : IsCompleteSegalSpace (Y _⦋1⦌))
    (hcol : IsSegalSpace (Y ⋙ (evaluation _ _).obj (op ⦋0⦌)))
    (hcol' : IsSegalSpace (Y' ⋙ (evaluation _ _).obj (op ⦋0⦌)))
    (hvert : ∀ (a : SimplexCategoryᵒᵖ) (l : ℕ) (z : ((Y.obj a) _⦋l⦌) _⦋0⦌),
      (∀ i, ((Y.obj a).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).op).app (op ⦋0⦌) z ∈
        Set.range (((ψ.app a).app (op ⦋0⦌)).app (op ⦋0⦌))) →
      z ∈ Set.range (((ψ.app a).app (op ⦋l⦌)).app (op ⦋0⦌)))
    (hadj : ∀ c : levelPoint Y' 1, HasAdjointCells Y (mapPoint ψ c) ∧
      ∀ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω →
        (SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk (mapPoint ψ c) →
          edgeOf Y ω 2 3 ∈ Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) ∧
        (SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk (mapPoint ψ c) →
          edgeOf Y ω 1 2 ∈ Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)))) :
    AdmitsAdjointCells Y' := by
  refine admitsAdjointCells_of_componentInclusion hψ hY hc
    (fun a e he₀ he₁ => hvert a 1 e fun i => ?_) (fun a t h => hvert a 2 t fun i => ?_)
    (fun ω hω => mem_range_of_edges
      (χ := Functor.whiskerRight ψ ((evaluation _ _).obj (op ⦋0⦌)))
      (fun l => hψ l _) hcol hcol' 3 ω hω) hadj
  · match i with
    | 0 => exact he₀
    | 1 => exact he₁
  · obtain ⟨j, k, hjk⟩ : ∃ (j : Fin 3) (k : Fin 2),
        SimplexCategory.const ⦋0⦌ ⦋1⦌ k ≫ SimplexCategory.δ j =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ i := by
      revert i; decide
    obtain ⟨w, hw⟩ := h j
    rw [← hjk, op_comp, Functor.map_comp, NatTrans.comp_app_apply]
    refine ⟨_, (congrArg (fun t => t.app (op ⦋0⦌) w)
      ((ψ.app a).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op)).trans ?_⟩
    exact congrArg (((Y.obj a).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op).app (op ⦋0⦌)) hw

/-- A cell of a space of arrows between objects of a part lies in the part when its underlying
cell does. -/
theorem mem_range_homSpaceMap {n : ℕ} {X X' : NUpleSimplicialSpace.{u} (n + 1)} {φ : X' ⟶ X}
    (hφ : ∀ K, IsComponentInclusion (φ.app K)) (x y : X'.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ)
    (z : ((X.homSpace (objMap φ x) (objMap φ y)).obj K) _⦋0⦌) :
    z ∈ Set.range (((homSpaceMap φ x y).app K).app (op ⦋0⦌)) ↔
      ((homSpaceArrow X _ _).app K).app (op ⦋0⦌) z ∈
        Set.range (((((curryMap φ).app (op ⦋1⦌)).app K)).app (op ⦋0⦌)) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨((homSpaceArrow X' x y).app K).app (op ⦋0⦌) w,
      (congrArg (fun k => (k.app K).app (op ⦋0⦌) w)
        (homSpaceMapOfEq_comp_fst φ (x := x) (y := y) rfl rfl)).symm⟩
  · intro hz
    obtain ⟨ψ, hψ⟩ := IsComponentInclusion.exists_lift_hoPullback
      (iX := ((curryMap φ).app (op ⦋1⦌)).app K)
      (iY := 𝟙 (Δ[0] : SSet.{u}))
      (iZ := ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)).app K)
      (hφ _) (.of_isIso (𝟙 _)) ((hφ _).tensorHom (hφ _))
      (congrArg (fun t => NatTrans.app t K) (show
        lift (X'.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X'.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
            ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) =
        (curryMap φ).app (op ⦋1⦌) ≫ lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) by ext : 1 <;> simp))
      (congrArg (fun t => NatTrans.app t K) (show lift (X'.objPoint x) (X'.objPoint y) ≫
          ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (X.objPoint (objMap φ x)) (X.objPoint (objMap φ y)) by
        ext : 1 <;> simp [objPoint_comp_curryMap]))
      (SSet.yonedaEquiv.symm z)
      (fun s => by
        erw [symm_comp_eq_const]
        exact (const_app_vertex _ s).symm ▸ hz)
      (fun s => ⟨_, rfl⟩)
    exact ⟨SSet.yonedaEquiv ψ, (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hψ).trans (Equiv.apply_symm_apply _ _))⟩

section Nested

variable {X X' : NUpleSimplicialSpace.{u} 4} {φ : X' ⟶ X} (x y : X'.Obj)
  (c d : (X'.homSpace x y).Obj)

/-- The map of the spaces of arrows between two arrows. -/
noncomputable abbrev nestedMap (φ : X' ⟶ X) (x y : X'.Obj) (c d : (X'.homSpace x y).Obj) :
    (X'.homSpace x y).homSpace c d ⟶
      (X.homSpace (objMap φ x) (objMap φ y)).homSpace (objMap (homSpaceMap φ x y) c)
        (objMap (homSpaceMap φ x y) d) :=
  homSpaceMap (homSpaceMap φ x y) c d

variable (hφ : ∀ K, IsComponentInclusion (φ.app K))

include hφ

/-- The map of the spaces of arrows between two arrows includes components. -/
theorem isComponentInclusion_nestedMap (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsComponentInclusion ((nestedMap φ x y c d).app K) :=
  isComponentInclusion_homSpaceMap (isComponentInclusion_homSpaceMap hφ x y) c d K

/-- A cell of a space of arrows between two arrows lies in the part when its underlying cell
does. -/
theorem mem_range_nestedMap (K : (Fin 2 → SimplexCategory)ᵒᵖ) (z) :
    z ∈ Set.range (((nestedMap φ x y c d).app K).app (op ⦋0⦌)) ↔
      ((arrowsOver (homSpaceArrow X (objMap φ x) (objMap φ y)) _ _).app K).app (op ⦋0⦌) z ∈
        Set.range ((φ.app
          (op ((consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋1⦌, K.unop))))).app (op ⦋0⦌)) :=
  (mem_range_homSpaceMap (isComponentInclusion_homSpaceMap hφ x y) c d K z).trans
    (mem_range_homSpaceMap hφ x y (op ((consFunctor 2).obj (⦋1⦌, K.unop))) _)

variable (htop : ∀ K (z : (X.obj K) _⦋0⦌),
  (∀ (K' : Fin 4 → SimplexCategory) (v : K' ⟶ K.unop), K' 3 = ⦋0⦌ →
    (X.map v.op).app (op ⦋0⦌) z ∈ Set.range ((φ.app (op K')).app (op ⦋0⦌))) →
  z ∈ Set.range ((φ.app K).app (op ⦋0⦌)))

include htop

/-- A cell of the 1- and 2-cells of the nested spaces lies in the part when its vertices in the
second direction do. -/
theorem mem_range_nestedMap_of_vertices (a l : SimplexCategory)
    (z : ((((X.homSpace (objMap φ x) (objMap φ y)).homSpace (objMap (homSpaceMap φ x y) c)
      (objMap (homSpaceMap φ x y) d)).cells 1).obj (op a)).obj (op l) _⦋0⦌)
    (h : ∀ i : Fin (l.len + 1),
      (((((X.homSpace (objMap φ x) (objMap φ y)).homSpace (objMap (homSpaceMap φ x y) c)
        (objMap (homSpaceMap φ x y) d)).cells 1).obj (op a)).map
          (SimplexCategory.const ⦋0⦌ l i).op).app (op ⦋0⦌) z ∈
        Set.range ((((cellsMap 1 (nestedMap φ x y c d)).app (op a)).app (op ⦋0⦌)).app (op ⦋0⦌))) :
    z ∈ Set.range ((((cellsMap 1 (nestedMap φ x y c d)).app (op a)).app (op l)).app (op ⦋0⦌)) := by
  let G := arrowsOver (homSpaceArrow X (objMap φ x) (objMap φ y))
    (objMap (homSpaceMap φ x y) c) (objMap (homSpaceMap φ x y) d)
  let J : SimplexCategory → Fin 4 → SimplexCategory := fun b => (consFunctor 3).obj
    (⦋1⦌, (consFunctor 2).obj (⦋1⦌, (cellIndexFunctor 1 2).obj (a, b)))
  refine (mem_range_nestedMap x y c d hφ (op ((cellIndexFunctor 1 2).obj (a, l))) z).2
    (htop _ _ fun K' v hK' => ?_)
  let i : Fin (l.len + 1) := (eqToHom hK'.symm ≫ v 3).toOrderHom 0
  let v' : K' ⟶ J ⦋0⦌ := Fin.cases (v 0) (Fin.cases (v 1)
    (Fin.cases (v 2) (Fin.cases (eqToHom hK') fun j => j.elim0)))
  let κ : (cellIndexFunctor 1 2).obj (a, ⦋0⦌) ⟶ (cellIndexFunctor 1 2).obj (a, l) :=
    (cellIndexFunctor 1 2).map ((𝟙 a, SimplexCategory.const ⦋0⦌ l i) :
      ((a, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (a, l))
  let ε : J ⦋0⦌ ⟶ J l := (consFunctor 3).map ((𝟙 ⦋1⦌, (consFunctor 2).map ((𝟙 ⦋1⦌, κ) :
      ((⦋1⦌, _) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, _))) :
    ((⦋1⦌, _) : SimplexCategory × (Fin 3 → SimplexCategory)) ⟶ (⦋1⦌, _))
  have hv : v' ≫ ε = v := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))) j
    · exact Category.comp_id (v 0)
    · exact Category.comp_id (v 1)
    · exact Category.comp_id (v 2)
    · refine (cancel_epi (eqToHom hK'.symm)).1 ?_
      show eqToHom hK'.symm ≫ eqToHom hK' ≫ SimplexCategory.const ⦋0⦌ l i =
        eqToHom hK'.symm ≫ v 3
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      ext t : 3
      rw [Subsingleton.elim (α := Fin 1) t 0]
      rfl
  obtain ⟨w, hw⟩ := h i
  have hG : (X.map ε.op).app (op ⦋0⦌)
      ((G.app (op ((cellIndexFunctor 1 2).obj (a, l)))).app (op ⦋0⦌) z) =
    (G.app (op ((cellIndexFunctor 1 2).obj (a, ⦋0⦌)))).app (op ⦋0⦌)
      ((((X.homSpace (objMap φ x) (objMap φ y)).homSpace _ _).map κ.op).app (op ⦋0⦌) z) :=
    (congrArg (fun t => t.app (op ⦋0⦌) z) (G.naturality κ.op)).symm
  have hmem := (mem_range_nestedMap x y c d hφ (op ((cellIndexFunctor 1 2).obj (a, ⦋0⦌))) _).1
    ⟨w, hw⟩
  obtain ⟨b, hb⟩ : (X.map ε.op).app (op ⦋0⦌)
      ((G.app (op ((cellIndexFunctor 1 2).obj (a, l)))).app (op ⦋0⦌) z) ∈
        Set.range ((φ.app (op (J ⦋0⦌))).app (op ⦋0⦌)) := hG ▸ hmem
  refine ⟨(X'.map v'.op).app (op ⦋0⦌) b, ?_⟩
  rw [← hv, op_comp, Functor.map_comp]
  exact (congrArg (fun t => t.app (op ⦋0⦌) b) (φ.naturality v'.op)).trans
    (congrArg ((X.map v'.op).app (op ⦋0⦌)) hb)

variable (hX' : IsNFoldSegal X') (hH : IsCompleteNFoldSegal
  ((X.homSpace (objMap φ x) (objMap φ y)).homSpace (objMap (homSpaceMap φ x y) c)
    (objMap (homSpaceMap φ x y) d)))

include hX' hH

/-- **Adjoints of 3-cells of the part**, in one space of arrows between arrows. -/
theorem admitsAdjointCells_homSpace_homSpace_of_componentInclusion
    (hadj : ∀ z : levelPoint (((X'.homSpace x y).homSpace c d).cells 1) 1,
      HasAdjointCells _ (mapPoint (cellsMap 1 (nestedMap φ x y c d)) z) ∧
      ∀ ω : levelPoint (((X.homSpace (objMap φ x) (objMap φ y)).homSpace
          (objMap (homSpaceMap φ x y) c) (objMap (homSpaceMap φ x y) d)).cells 1) 4,
        AdmitsAdjoints.IsAdjunctionCell _ ω →
        (SSet.π₀.mk (edgeOf _ ω 1 2) =
            SSet.π₀.mk (mapPoint (cellsMap 1 (nestedMap φ x y c d)) z) →
          edgeOf _ ω 2 3 ∈ Set.range
            ((((cellsMap 1 (nestedMap φ x y c d)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) ∧
        (SSet.π₀.mk (edgeOf _ ω 2 3) =
            SSet.π₀.mk (mapPoint (cellsMap 1 (nestedMap φ x y c d)) z) →
          edgeOf _ ω 1 2 ∈ Set.range
            ((((cellsMap 1 (nestedMap φ x y c d)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)))) :
    AdmitsAdjointCells (((X'.homSpace x y).homSpace c d).cells 1) := by
  have hH' := (hX'.homSpace x y).homSpace c d
  have hψ := fun a b => isComponentInclusion_nestedMap x y c d hφ
    (op ((cellIndexFunctor 1 2).obj (unop a, unop b)))
  exact admitsAdjointCells_of_componentInclusion_of_vertices hψ (fun _ _ => hH.2.1 _)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hH.2.2 _) _)
    (hH.1.1.isSegalSpace_cells_column one_pos (by omega) (op ⦋0⦌))
    (hH'.1.isSegalSpace_cells_column one_pos (by omega) (op ⦋0⦌))
    (fun a l => mem_range_nestedMap_of_vertices x y c d hφ htop a.unop ⦋l⦌) hadj

end Nested

end BraidedDualizability.FramedPart
