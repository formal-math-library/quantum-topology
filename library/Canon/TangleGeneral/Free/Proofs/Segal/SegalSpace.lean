import Canon.Bridge.Proofs.HigherCat.SegalSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.DeformedSquare
import Canon.TangleGeneral.Free.Proofs.Constancy
import Canon.TangleGeneral.Free.Proofs.Segal.LiftPrism
import Canon.TangleGeneral.Free.Proofs.Segal.NormalPath
import Canon.TangleGeneral.Free.Proofs.Segal.Pullback

/-!
# The Segal condition for continuous families of labelled tangles

In each direction the Segal squares of the diagram of continuous families of labelled members are
strict pullbacks, and all levels deform compatibly to families on narrowed normal intervals.
After this deformation a path in the level with one interval in the direction lifts from a
prescribed start, so the squares are homotopy pullbacks.  With constancy behind an index `0` the
continuous families of framed tangles form a Segal space in `k + n` directions.

## Main results

* `TangleGeneral.Segal.isSegalSpace_slice_diagram`: the Segal condition in each direction.
* `TangleGeneral.Segal.isNFoldSegal_diagram`: the continuous families of framed tangles form a
  `(k + n)`-fold Segal space.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord
open Canon Canon.Bordism TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (labelModel baseMap)
open HigherCat (NUpleSimplicialSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Segal

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}


/-- Normalised members at the end commute with changes of the simplex. -/
theorem normalMember_one_map {K : Fin (k + n) → ℕ} {L L' : SimplexCategoryᵒᵖ}
    (v : ((labelModel π).level K).obj L) (i : Fin (k + n)) (t : Fin (K i + 1)) (f : L ⟶ L')
    (s : Canon.TopologicalSimplex L'.unop.len) :
    normalMember (((labelModel π).level K).map f v) i t (.const _ 1) s =
      normalMember v i t (.const _ 1) (Canon.TopologicalSimplex.map f.unop s) :=
  (normalMember_reindex (v := v) (v' := ((labelModel π).level K).map f v) (u := .const _ 1)
    (fun _ ↦ OrderHom.id) f.unop (fun _ ↦ ((labelModel π).regrid_self v.2 _).symm) rfl
    (fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩) s).trans
      ((labelModel π).regrid_self (isTangFamily_normalMember v i t (.const _ 1)) _)

/-- Normalised members at the end commute with the maps of the diagram along a direction which
keep the marked interval. -/
theorem normalMember_one_select {i : Fin (k + n)} {K K' : Fin (k + n) → SimplexCategory}
    (u : K' ⟶ K) {L : SimplexCategoryᵒᵖ} (v : ((labelModel π).diagram.obj (op K)).obj L)
    {t : Fin ((K i).len + 1)} {t' : Fin ((K' i).len + 1)} (ht : (u i).toOrderHom t' = t)
    (hu : ∀ j, j ≠ i → (K' j).len = (K j).len ∧ ∀ y, ((u j).toOrderHom y : ℕ) = y)
    (s : Canon.TopologicalSimplex L.unop.len) :
    normalMember (K := fun j ↦ (K' j).len) (L := L)
        (((labelModel π).diagram.map u.op).app L v) i t' (.const _ 1) s =
      (labelModel π).select (fun j ↦ (u j).toOrderHom)
        (normalMember (K := fun j ↦ (K j).len) (L := L) v i t (.const _ 1) s) := by
  let y : ((labelModel π).level fun j ↦ (K j).len).obj L := v
  let y' : ((labelModel π).level fun j ↦ (K' j).len).obj L :=
    ((labelModel π).diagram.map u.op).app L v
  have h := normalMember_reindex (v := y) (v' := y') (t := t)
    (u := (.const _ 1 : C(Canon.TopologicalSimplex L.unop.len, unitInterval)))
    (fun j ↦ (u j).toOrderHom) (𝟙 L.unop)
    (fun r ↦ by rw [Canon.TopologicalSimplex.map_id]; rfl) ht hu s
  rw [Canon.TopologicalSimplex.map_id] at h
  exact h

/-- After normalising, a path in the level with one interval in the direction lifts from a
prescribed start along the restriction to the last interval. -/
theorem exists_pathLift {i : Fin (k + n)} {K K' : Fin (k + n) → SimplexCategory} (u : K' ⟶ K)
    (hK' : (K' i).len = 0) (hlast : ∀ t, (u i).toOrderHom t = Fin.last _)
    (hu : ∀ j, j ≠ i → (K' j).len = (K j).len ∧ ∀ y, ((u j).toOrderHom y : ℕ) = y)
    (l : ℕ) (x : Δ[l] ⟶ (labelModel π).diagram.obj (op K))
    (γ : Δ[l] ⊗ Δ[1] ⟶ (labelModel π).diagram.obj (op K'))
    (h₀ : SSet.ι₀ ≫ γ = x ≫ (labelModel π).diagram.map u.op) :
    ∃ P : Δ[l] ⊗ Δ[1] ⟶ (labelModel π).diagram.obj (op K),
      SSet.ι₀ ≫ P = x ≫ SSet.ι₁ ≫ normalHomotopy π i K (Fin.last _) ∧
      P ≫ (labelModel π).diagram.map u.op = γ ≫ SSet.ι₁ ≫ normalHomotopy π i K' 0 := by
  have := kanComplex_diagram π (op K')
  obtain ⟨w, hw⟩ := exists_prism_extension γ
  let x₀ := SSet.yonedaEquiv x
  let p₀ : ⦋l⦌ ⟶ ⦋2 * l + 1⦌ := prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ 0)
  have hxw : ((labelModel π).diagram.map u.op).app _ x₀ =
      ((labelModel π).diagram.obj (op K')).map p₀.op w :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋l⦌))).symm.trans (hw _ _)
  have hMQ : ∀ s, (labelModel π).select (fun j ↦ (u j).toOrderHom)
      (normalMember x₀ i (Fin.last _) (.const _ 1) s) =
        normalMember w i 0 (.const _ 1) (Canon.TopologicalSimplex.map p₀ s) := fun s ↦
    ((normalMember_one_select u x₀ (hlast 0) hu s).symm.trans
      (by rw [hxw]; rfl)).trans (normalMember_one_map w i 0 p₀.op s)
  obtain ⟨M', hM', h₁, h₂⟩ := exists_lift_prism i (fun j ↦ (u j).toOrderHom) hu hK' hlast
    (isTangFamily_normalMember x₀ i (Fin.last _) (.const _ 1))
    (isTangFamily_normalMember w i 0 (.const _ 1))
    (fun _ ↦ isNormalAt_normalMember _ _ _ _ rfl) (fun _ ↦ isNormalAt_normalMember _ _ _ _ rfl)
    hMQ
  let M₀ : ((labelModel π).diagram.obj (op K)).obj (op ⦋2 * l + 1⦌) := ⟨M', hM'⟩
  refine ⟨prismInclusion l ≫ SSet.yonedaEquiv.symm M₀, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    refine Subtype.ext ((funext h₁ : M' ∘ Canon.TopologicalSimplex.map p₀ = _).trans ?_)
    refine Eq.trans (funext fun s ↦ ?_) (ι₁_normalHomotopy_app i K (Fin.last _) x₀).symm
    rfl
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    obtain ⟨θ, e⟩ := z
    have hz := hw (SSet.stdSimplex.objEquiv θ) (SSet.stdSimplex.objEquiv e)
    simp only [Equiv.symm_apply_apply] at hz
    let q := prismJoin (SSet.stdSimplex.objEquiv θ) (SSet.stdSimplex.objEquiv e)
    let w' := ((labelModel π).diagram.obj (op K')).map q.op w
    refine Eq.trans ?_ (congrArg ((SSet.ι₁ ≫ normalHomotopy π i K' 0).app L) hz.symm)
    refine Subtype.ext (Eq.trans (funext fun s ↦ ?_) (ι₁_normalHomotopy_app i K' 0 w').symm)
    exact (h₂ (SSet.stdSimplex.objEquiv θ) (SSet.stdSimplex.objEquiv e) s).trans
      (congrArg (narrow (1 : ℝ)) (normalMember_one_map w i 0 q.op s).symm)

variable (π) in
/-- The diagram of continuous families of labelled members satisfies the Segal condition in each
direction. -/
theorem isSegalSpace_slice_diagram (i : Fin (k + n)) (K : Fin (k + n) → SimplexCategory) :
    HigherCat.IsSegalSpace (NUpleSimplicialSpace.slice (labelModel π).diagram i K) := by
  refine ⟨fun a ↦ kanComplex_diagram π _, fun p q ↦ ?_⟩
  let F : Fin (k + n) → SimplexCategory ⥤ SimplexCategory := fun j ↦
    if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (K j)
  have hi : F i = 𝟭 _ := if_pos rfl
  have hF : ∀ j, j ≠ i → ∃ c, F j = (Functor.const _).obj c := fun j hj ↦ ⟨K j, if_neg hj⟩
  have hcat := isConcatenation_direction F hi hF p q
  have hu : ∀ {a b : SimplexCategory} (φ : a ⟶ b) (j : Fin (k + n)), j ≠ i →
      ((F j).obj a).len = ((F j).obj b).len ∧ ∀ y, (((F j).map φ).toOrderHom y : ℕ) = y :=
    fun φ j hj ↦ by
      obtain ⟨c, hc⟩ := hF j hj
      rw [hc]
      exact ⟨rfl, fun _ ↦ rfl⟩
  have hzero : ((F i).obj ⦋0⦌).len = 0 := by rw [hi]; rfl
  let lev : SimplexCategory → Fin (k + n) → SimplexCategory := fun a ↦ (Functor.pi' F).obj a
  have : ∀ a, SSet.KanComplex ((labelModel π).diagram.obj (op (lev a))) :=
    fun a ↦ kanComplex_diagram π _
  have : ∀ m : ℕ, SSet.KanComplex
      ((NUpleSimplicialSpace.slice (labelModel π).diagram i K) _⦋m⦌) :=
    fun m ↦ kanComplex_diagram π _
  have hS := isPullback_segalSquare π i K p q
  rw [← HigherCat.Bridge.frontIncl_eq, ← HigherCat.Bridge.backIncl_eq] at hS ⊢
  refine HigherCat.Bridge.isHomotopyPullback_of_canon
    (isHomotopyPullback_of_deformed_pathLifting (W := (labelModel π).diagram.obj (op (lev ⦋p + q⦌)))
      (X := (labelModel π).diagram.obj (op (lev ⦋p⦌)))
      (Y := (labelModel π).diagram.obj (op (lev ⦋q⦌)))
      (Z := (labelModel π).diagram.obj (op (lev ⦋0⦌))) hS
      (normalHomotopy π i (lev ⦋p + q⦌)
        (((F i).map (SimplicialSpace.frontIncl p q)).toOrderHom (Fin.last _)))
      (normalHomotopy π i (lev ⦋p⦌) (Fin.last _)) (normalHomotopy π i (lev ⦋q⦌) 0)
      (normalHomotopy π i (lev ⦋0⦌) 0) (ι₀_normalHomotopy _ _ _) (ι₀_normalHomotopy _ _ _)
      (ι₀_normalHomotopy _ _ _) (ι₀_normalHomotopy _ _ _)
      (normalHomotopy_map ((Functor.pi' F).map (SimplicialSpace.frontIncl p q)) rfl (hu _))
      (normalHomotopy_map ((Functor.pi' F).map (SimplicialSpace.backIncl p q))
        hcat.left_last_eq_right_zero.symm (hu _))
      (normalHomotopy_map ((Functor.pi' F).map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)))
        (hcat.middle_left 0) (hu _))
      (normalHomotopy_map ((Functor.pi' F).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0))
        (hcat.middle_right 0) (hu _))
      (exists_pathLift ((Functor.pi' F).map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p))) hzero
        hcat.middle_left (hu _)))

/-- The continuous families of framed tangles form a `(k + n)`-fold Segal space. -/
theorem isNFoldSegal_diagram (k n : ℕ) :
    HigherCat.IsNFoldSegal (labelModel (baseMap 0 k n)).diagram :=
  ⟨fun i K ↦ isSegalSpace_slice_diagram _ i K, fun i K ↦
    isEssentiallyConstant_freeze_diagram k n i K⟩

end TangleGeneral.Segal
