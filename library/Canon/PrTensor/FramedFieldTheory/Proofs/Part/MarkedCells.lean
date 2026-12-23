/-
Cells of the marked part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.HomSpaceCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedPart

/-!
# Cells of the marked part

The marked part changes the objects of every level in the first direction, so it is an
equivalence in the levels with first index `0` and cartesian over the vertices of the second
direction.

## Main results

* `BraidedDualizability.FramedPart.isWeakEquivalence_markedPartι_zero`
* `BraidedDualizability.FramedPart.isHomotopyPullback_markedPartι_one`
* `BraidedDualizability.FramedPart.isWeakEquivalence_cellsMap_zero_of_levels`,
  `isHomotopyPullback_cellsMap_one_of_levels`
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  MonoidalCategory CartesianMonoidalCategory

namespace BraidedDualizability.FramedPart

/-- A square over the vertices read on the levels with fixed later indices. -/
theorem isHomotopyPullback_firstSlice_of_curryMap {m : ℕ}
    {Z Z' : NUpleSimplicialSpace.{u} (m + 1)} (ψ : Z' ⟶ Z) (k : Fin m → SimplexCategory)
    (h : IsHomotopyPullback (((curryMap ψ).app (op ⦋1⦌)).app (op k))
      (lift ((Z'.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op k))
        ((Z'.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op k)))
      (lift ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op k))
        ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op k)))
      (((curryMap ψ).app (op ⦋0⦌)).app (op k) ⊗ₘ ((curryMap ψ).app (op ⦋0⦌)).app (op k))) :
    IsHomotopyPullback (ψ.app ((firstSlice k).obj (op ⦋1⦌))) (endsMap (firstSlice k ⋙ Z'))
      (endsMap (firstSlice k ⋙ Z))
      (ψ.app ((firstSlice k).obj (op ⦋0⦌)) ⊗ₘ ψ.app ((firstSlice k).obj (op ⦋0⦌))) :=
  h

section Repointed

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ A ⋙ objectSpace n} {j : J} [SSet.KanComplex (Q.obj j)]

/-- A change of objects of an essentially constant space along an equivalence is an
equivalence. -/
theorem isWeakEquivalence_repointedι_app (hA : ∀ K, SSet.KanComplex ((A.obj j).obj K))
    (hc : IsEssentiallyConstant (A.obj j)) (hg : IsWeakEquivalence (g.app j))
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((repointedι A g).app j).app K) := by
  rw [repointedι_app_app]
  refine (isWeakEquivalence_fst_repointedLevels hA _ _ ?_).comp ?_
  · exact hg.comp (hc.isWeakEquivalence_map_op
      ((consFunctor n).map (Prod.mkHom (𝟙 ⦋0⦌) (toZero fun i => K.unop i.succ))))
  · exact @isWeakEquivalence_of_isIso _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _
      (@isIso_op _ _ _ _ _ (isIso_relabelFirst n K.unop)))

/-- A change of objects is cartesian over the vertices of the first direction. -/
theorem isHomotopyPullback_repointedι_firstSlice (hA : ∀ K, SSet.KanComplex ((A.obj j).obj K))
    (k : Fin n → SimplexCategory) :
    IsHomotopyPullback (((repointedι A g).app j).app ((firstSlice k).obj (op ⦋1⦌)))
      (endsMap (firstSlice k ⋙ (repointed A g).obj j)) (endsMap (firstSlice k ⋙ A.obj j))
      (((repointedι A g).app j).app ((firstSlice k).obj (op ⦋0⦌)) ⊗ₘ
        ((repointedι A g).app j).app ((firstSlice k).obj (op ⦋0⦌))) := by
  have : SSet.KanComplex (((A.obj j).curry _⦋1⦌).obj (op k)) := hA _
  have : SSet.KanComplex (((A.obj j).curry _⦋0⦌).obj (op k)) := hA _
  have := kanComplex_tensor (((A.obj j).curry _⦋0⦌).obj (op k))
    (((A.obj j).curry _⦋0⦌).obj (op k))
  have : SSet.KanComplex ((((repointed A g).obj j).curry _⦋0⦌).obj (op k)) :=
    kanComplex_repointed hA _
  have := kanComplex_tensor ((((repointed A g).obj j).curry _⦋0⦌).obj (op k))
    ((((repointed A g).obj j).curry _⦋0⦌).obj (op k))
  have sq := isPullback_repointedι_levelOne (A := A) (g := g) j (op k)
  have := fibration_repointedι_zero_tensor (g := g) hA (op k)
  have hp := (isHomotopyPullback_iff sq.w.symm).2
    (isWeakEquivalence_hoPullback_lift_of_isPullback sq)
  exact isHomotopyPullback_firstSlice_of_curryMap _ k hp

end Repointed

section JoinFirst

variable {m : ℕ}

/-- Over a first index a map put back in front is the map. -/
theorem curryMap_joinFirst_map_comp_splitJoin {L : SimplicialObject (NUpleSimplicialSpace.{u} m)}
    {X : NUpleSimplicialSpace.{u} (m + 1)} (ψ : L ⟶ (splitFirst m).obj X) (a : SimplexCategory)
    (K : Fin m → SimplexCategory) :
    ((curryMap ((joinFirst m).map ψ ≫ (splitJoin m).app X)).app (op a)).app (op K) =
      (ψ.app (op a)).app (op K) := by
  have h : relabelFirst m ((consFunctor m).obj (a, K)) = 𝟙 _ :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  have h' : X.map (relabelFirst m ((consFunctor m).obj (a, K))).op = 𝟙 _ :=
    (congrArg (fun t => X.map t.op) h).trans (X.map_id _)
  refine Eq.trans (b := (ψ.app (op a)).app (op K) ≫
    X.map (relabelFirst m ((consFunctor m).obj (a, K))).op) rfl ?_
  exact (congrArg (_ ≫ ·) h').trans (Category.comp_id _)

/-- A map which is an equivalence over a first index is one when put back in front. -/
theorem isWeakEquivalence_curryMap_joinFirst {L : SimplicialObject (NUpleSimplicialSpace.{u} m)}
    {X : NUpleSimplicialSpace.{u} (m + 1)} (ψ : L ⟶ (splitFirst m).obj X) (a : SimplexCategory)
    (h : ∀ K, IsWeakEquivalence ((ψ.app (op a)).app K)) (K : (Fin m → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      (((curryMap ((joinFirst m).map ψ ≫ (splitJoin m).app X)).app (op a)).app K) :=
  (congrArg IsWeakEquivalence (curryMap_joinFirst_map_comp_splitJoin ψ a K.unop)).mpr (h K)

/-- A map cartesian over the vertices at a first index stays so when put back in front. -/
theorem isHomotopyPullback_curryMap_joinFirst
    {L : SimplicialObject (NUpleSimplicialSpace.{u} (m + 1))}
    {X : NUpleSimplicialSpace.{u} (m + 1 + 1)}
    (ψ : L ⟶ (splitFirst (m + 1)).obj X) (a : SimplexCategory) (k : Fin m → SimplexCategory)
    (h : IsHomotopyPullback ((ψ.app (op a)).app ((firstSlice k).obj (op ⦋1⦌)))
      (endsMap (firstSlice k ⋙ L.obj (op a))) (endsMap (firstSlice k ⋙ X.curry.obj (op a)))
      ((ψ.app (op a)).app ((firstSlice k).obj (op ⦋0⦌)) ⊗ₘ
        (ψ.app (op a)).app ((firstSlice k).obj (op ⦋0⦌)))) :
    IsHomotopyPullback
      (((curryMap ((joinFirst (m + 1)).map ψ ≫ (splitJoin (m + 1)).app X)).app (op a)).app
        ((firstSlice k).obj (op ⦋1⦌)))
      (endsMap (firstSlice k ⋙ ((joinFirst (m + 1)).obj L).curry.obj (op a)))
      (endsMap (firstSlice k ⋙ X.curry.obj (op a)))
      (((curryMap ((joinFirst (m + 1)).map ψ ≫ (splitJoin (m + 1)).app X)).app (op a)).app
          ((firstSlice k).obj (op ⦋0⦌)) ⊗ₘ
        ((curryMap ((joinFirst (m + 1)).map ψ ≫ (splitJoin (m + 1)).app X)).app (op a)).app
          ((firstSlice k).obj (op ⦋0⦌))) := by
  have hmap : ∀ {K K' : (Fin (m + 1) → SimplexCategory)ᵒᵖ} (θ : K ⟶ K'),
      (((joinFirst (m + 1)).obj L).curry.obj (op a)).map θ = (L.obj (op a)).map θ := fun θ =>
    ((Category.id_comp _).symm.trans
      ((joinFirstCurryObjIso L a).hom.naturality θ).symm).trans (Category.comp_id _)
  have e : endsMap (firstSlice k ⋙ ((joinFirst (m + 1)).obj L).curry.obj (op a)) =
      endsMap (firstSlice k ⋙ L.obj (op a)) := congrArg₂ lift (hmap _) (hmap _)
  have e' := fun b : SimplexCategory => curryMap_joinFirst_map_comp_splitJoin ψ a
    ((firstSlice k).obj (op b)).unop
  rw [e, e' ⦋1⦌, e' ⦋0⦌]
  exact h

end JoinFirst

variable {n : ℕ} {J : Type w} [Category.{v} J] {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {p : M ⟶ rowObjects B}

/-- The projection of the levels of the marked part in the first direction. -/
noncomputable abbrev markedLevelsι (j : J) :
    (markedLevels B p).obj j ⟶ (splitFirst (n + 1)).obj (B.obj j) :=
  (Functor.curry.map (repointedι (rows B) p)).app j ≫
    (Functor.currying.unitIso.app (B ⋙ splitFirst (n + 1))).inv.app j

/-- The levels of the projection are the projections of the levels. -/
theorem markedLevelsι_app (j : J) (a : SimplexCategoryᵒᵖ) :
    (markedLevelsι (B := B) (p := p) j).app a = (repointedι (rows B) p).app (j, a) :=
  Category.comp_id (X := (repointed (rows B) p).obj (j, a)) (Y := (rows B).obj (j, a)) _

/-- The marked part is an equivalence in the levels with first index `0`. -/
theorem isWeakEquivalence_markedPartι_zero {j : J} (hB : IsNFoldSegal (B.obj j))
    (hp : ∀ x, IsCovering (p.app x))
    (h₀ : Function.Bijective ((p.app (j, op ⦋0⦌)).app (op ⦋0⦌)))
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((curryMap ((markedPartι B p).app j)).app (op ⦋0⦌)).app K) := by
  have kR : ∀ K, SSet.KanComplex (((rows B).obj (j, op ⦋0⦌)).obj K) := fun K =>
    hB.1.kanComplex_obj 0 ((consFunctor (n + 1)).obj (⦋0⦌, K.unop))
  have : SSet.KanComplex ((rowObjects B).obj (j, op ⦋0⦌)) := kR _
  have := (hp (j, op ⦋0⦌)).kanComplex
  have : IsIso (p.app (j, op ⦋0⦌)) := (hp (j, op ⦋0⦌)).isIso_of_bijective h₀
  refine isWeakEquivalence_curryMap_joinFirst (markedLevelsι (B := B) (p := p) j) ⦋0⦌
    (fun K => ?_) K
  exact (congrArg (fun t => IsWeakEquivalence (NatTrans.app t K)) (markedLevelsι_app j _)).mpr
    (isWeakEquivalence_repointedι_app (A := rows B) (g := p) kR
      (isEssentiallyConstant_splitFirst_obj_zero _ (hB.2 0 _))
      (isWeakEquivalence_of_isIso _) K)

/-- The marked part is cartesian over the vertices of the second direction. -/
theorem isHomotopyPullback_markedPartι_one {j : J}
    (hB : ∀ K, SSet.KanComplex ((B.obj j).obj K)) (hp : ∀ x, IsCovering (p.app x))
    (k : Fin n → SimplexCategory) :
    IsHomotopyPullback
      (((curryMap ((markedPartι B p).app j)).app (op ⦋1⦌)).app ((firstSlice k).obj (op ⦋1⦌)))
      (endsMap (firstSlice k ⋙ ((markedPart B p).obj j).curry _⦋1⦌))
      (endsMap (firstSlice k ⋙ (B.obj j).curry _⦋1⦌))
      (((curryMap ((markedPartι B p).app j)).app (op ⦋1⦌)).app ((firstSlice k).obj (op ⦋0⦌)) ⊗ₘ
        ((curryMap ((markedPartι B p).app j)).app (op ⦋1⦌)).app
          ((firstSlice k).obj (op ⦋0⦌))) := by
  have kR : ∀ K, SSet.KanComplex (((rows B).obj (j, op ⦋1⦌)).obj K) := fun K =>
    hB (op ((consFunctor (n + 1)).obj (⦋1⦌, K.unop)))
  have : SSet.KanComplex ((rowObjects B).obj (j, op ⦋1⦌)) := kR _
  have := (hp (j, op ⦋1⦌)).kanComplex
  refine isHomotopyPullback_curryMap_joinFirst (markedLevelsι (B := B) (p := p) j) ⦋1⦌ k ?_
  rw [markedLevelsι_app]
  exact isHomotopyPullback_repointedι_firstSlice (A := rows B) (g := p) kR k

/-- A map which is an equivalence in the levels with first index `0` is an equivalence on the
row of objects of the cells. -/
theorem isWeakEquivalence_cellsMap_zero_of_levels {m : ℕ}
    {X X' : NUpleSimplicialSpace.{u} (m + 1 + 1)} (φ : X' ⟶ X)
    (h₀ : ∀ K, IsWeakEquivalence (((curryMap φ).app (op ⦋0⦌)).app K)) (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((Bridge.cellsMap 1 φ).app (op ⦋0⦌)).app b) := by
  let θ : ∀ Z : NUpleSimplicialSpace.{u} (m + 1 + 1),
      ((Z.cells 1).obj (op ⦋0⦌)).obj b ⟶ (Z.curry.obj (op ⦋0⦌)).obj ((onePlace m).op.obj b) :=
    fun Z => ((cellsPlace Z).hom.app (op ⦋0⦌)).app b
  have : IsIso (θ X) := (((cellsPlace X).app _).app b).isIso_hom
  have : IsIso (θ X') := (((cellsPlace X').app _).app b).isIso_hom
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso (θ X)) ?_
  exact (congrArg IsWeakEquivalence
    (congrArg (fun t => (t.app (op ⦋0⦌)).app b) (cellsMap_comp_cellsPlace φ))).mpr
      ((isWeakEquivalence_of_isIso (θ X')).comp (h₀ _))

/-- A map cartesian over the vertices of the second direction is full and faithful on the row of
1-morphisms of the cells. -/
theorem isHomotopyPullback_cellsMap_one_of_levels {m : ℕ}
    {X X' : NUpleSimplicialSpace.{u} (m + 1 + 1)} (φ : X' ⟶ X)
    (h₁ : IsHomotopyPullback
      (((curryMap φ).app (op ⦋1⦌)).app ((firstSlice (zeroIndex m)).obj (op ⦋1⦌)))
      (endsMap (firstSlice (zeroIndex m) ⋙ X'.curry _⦋1⦌))
      (endsMap (firstSlice (zeroIndex m) ⋙ X.curry _⦋1⦌))
      (((curryMap φ).app (op ⦋1⦌)).app ((firstSlice (zeroIndex m)).obj (op ⦋0⦌)) ⊗ₘ
        ((curryMap φ).app (op ⦋1⦌)).app ((firstSlice (zeroIndex m)).obj (op ⦋0⦌)))) :
    IsHomotopyPullback (((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋1⦌))
      (endsMap ((X'.cells 1).obj (op ⦋1⦌))) (endsMap ((X.cells 1).obj (op ⦋1⦌)))
      (((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ
        ((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋0⦌)) := by
  let θ : ∀ (Z : NUpleSimplicialSpace.{u} (m + 1 + 1)) (b : SimplexCategoryᵒᵖ),
      ((Z.cells 1).obj (op ⦋1⦌)).obj b ⟶ (Z.curry.obj (op ⦋1⦌)).obj ((onePlace m).op.obj b) :=
    fun Z b => ((cellsPlace Z).hom.app (op ⦋1⦌)).app b
  have hn : ∀ b, ((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app b ≫ θ X b =
      θ X' b ≫ ((curryMap φ).app (op ⦋1⦌)).app ((onePlace m).op.obj b) := fun b =>
    congrArg (fun t => (t.app (op ⦋1⦌)).app b) (cellsMap_comp_cellsPlace φ)
  have hv : ∀ Z : NUpleSimplicialSpace.{u} (m + 1 + 1),
      endsMap ((Z.cells 1).obj (op ⦋1⦌)) ≫ (θ Z (op ⦋0⦌) ⊗ₘ θ Z (op ⦋0⦌)) =
        θ Z (op ⦋1⦌) ≫ endsMap (firstSlice (zeroIndex m) ⋙ Z.curry _⦋1⦌) :=
    fun Z => endsMap_naturality (Z := firstSlice (zeroIndex m) ⋙ Z.curry _⦋1⦌)
      ((cellsPlace Z).hom.app (op ⦋1⦌))
  have hθ : ∀ Z b, IsIso (θ Z b) := fun Z b =>
    (((cellsPlace Z).app (op ⦋1⦌)).app b).isIso_hom
  have := hθ X (op ⦋0⦌)
  have := hθ X' (op ⦋0⦌)
  have := hθ X (op ⦋1⦌)
  have := hθ X' (op ⦋1⦌)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
    (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _)
    (isWeakEquivalence_of_isIso _) (hn _) (hv X') (hv X) ?_
    (endsMap_naturality _).symm h₁.w).2 h₁
  simp only [tensorHom_comp_tensorHom]
  exact congrArg (fun t => t ⊗ₘ t) (hn _)

/-- The marked part is an equivalence on the row of objects of the cells. -/
theorem isWeakEquivalence_cellsMap_markedPartι_zero {j : J} (hB : IsNFoldSegal (B.obj j))
    (hp : ∀ x, IsCovering (p.app x))
    (h₀ : Function.Bijective ((p.app (j, op ⦋0⦌)).app (op ⦋0⦌))) (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((Bridge.cellsMap 1 ((markedPartι B p).app j)).app (op ⦋0⦌)).app b) :=
  isWeakEquivalence_cellsMap_zero_of_levels (m := n) _
    (isWeakEquivalence_markedPartι_zero hB hp h₀) b

/-- The marked part is full and faithful on the row of 1-morphisms of the cells. -/
theorem isHomotopyPullback_cellsMap_markedPartι_one {j : J} (hB : IsNFoldSegal (B.obj j))
    (hp : ∀ x, IsCovering (p.app x)) :
    IsHomotopyPullback (((Bridge.cellsMap 1 ((markedPartι B p).app j)).app (op ⦋1⦌)).app (op ⦋1⦌))
      (endsMap ((((markedPart B p).obj j).cells 1).obj (op ⦋1⦌)))
      (endsMap (((B.obj j).cells 1).obj (op ⦋1⦌)))
      (((Bridge.cellsMap 1 ((markedPartι B p).app j)).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ
        ((Bridge.cellsMap 1 ((markedPartι B p).app j)).app (op ⦋1⦌)).app (op ⦋0⦌)) := by
  have h₁ := isHomotopyPullback_markedPartι_one (fun K => hB.1.kanComplex_obj 0 K.unop) hp
    (B := B) (p := p) (j := j) (zeroIndex n)
  revert h₁
  generalize (markedPartι B p).app j = φ
  revert φ
  generalize (markedPart B p).obj j = C
  revert hB
  generalize B.obj j = X
  intro hB φ h₁
  exact isHomotopyPullback_cellsMap_one_of_levels φ h₁

end BraidedDualizability.FramedPart
