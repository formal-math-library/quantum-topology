import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfMembership.Straighten
import Canon.TangleGeneral.Values.Proofs.BaseStep.Gluing
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandTriangle

/-!
# The square and the triangle of the corner of the hemisphere

The bowl of the round sphere is the labelled sphere, and the windows of the corner of the lower
hemisphere select at its square those of the lower half of the split sphere and at its triangle
those of the doubly split middle face.  So a corner whose square and triangle are the images of
these under a map out of the lower half has the component of the image of the birth's corner.

## Main definitions

* `TangleGeneral.Values.halfSquare`, `halfTriangle`: the two tangles.

## Main results

* `TangleGeneral.Values.map_lowerElement_halfSquare`: the square is the lower half.
* `TangleGeneral.Values.halfTriangle_eq`: the triangle is the doubly split middle face.
* `TangleGeneral.Values.π₀_mk_eq_regionCorner_halfBirth`: **corners with these values are the
  corners of births.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.DimensionTwo (DualPart.cellIndex DualPart.pairFace_mem_corner)
open CobordismLow.Local (pairCorner pairIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Identifications of multi-indices keep the values. -/
theorem toOrderHom_unop_iso {N : ℕ} {a b : (Fin N → SimplexCategory)ᵒᵖ} (e : a ≅ b) (i : Fin N)
    (y : Fin ((b.unop i).len + 1)) : ((e.hom.unop i).toOrderHom y : ℕ) = y := by
  have : IsIso (e.hom.unop i) := ⟨e.inv.unop i, congrFun (congrArg Quiver.Hom.unop e.inv_hom_id) i,
    congrFun (congrArg Quiver.Hom.unop e.hom_inv_id) i⟩
  generalize e.hom.unop i = f at this
  have h : b.unop i = a.unop i := SimplexCategory.skeletal ⟨asIso f⟩
  revert f y
  rw [h]
  intro y f _
  rw [SimplexCategory.eq_id_of_isIso f]
  rfl

/-- A map of plane indices with given values acts by them behind the cube. -/
theorem planeIndex_map_values {K K' : Fin 2 → SimplexCategory} (θ : K' ⟶ K) (F : Fin 2 → ℕ → ℕ)
    (hF : ∀ r (y : Fin ((K' r).len + 1)), ((θ r).toOrderHom y : ℕ) = F r y) :
    ∀ (j : ℕ) (i : Fin (j + 2)) (y : Fin (((planeIndex j).obj K' i).len + 1)),
      (((planeIndex j).map θ i).toOrderHom y : ℕ) =
        if (i : ℕ) < j then (y : ℕ) else if (i : ℕ) = j then F 0 y else F 1 y := by
  intro j
  induction j with
  | zero =>
    intro i y
    fin_cases i <;> exact hF _ y
  | succ j ih =>
    intro i y
    induction i using Fin.cases with
    | zero => exact (if_pos (Nat.succ_pos j)).symm
    | succ i =>
      refine (ih i y).trans ?_
      simp

/-- **A family cut out by the equation of the sphere is the labelled sphere.** -/
theorem Equation.gaussSimplex_eq_sphereSimplex {c m l : ℕ} {K : Fin (c + 1 + m) → ℕ}
    (H : Equation c m l K)
    (e : ∀ (y : Fin (c + 1 + m) → ℝ) (s : ExtSimplex l), H.eqn (y, s.1) = sphereEqn c (y, s.1))
    {I : ∀ i, IntSimplex (K i) l} (eI : H.I = I)
    (hI : IsPlacedSphere I) : H.gaussSimplex = sphereSimplex I hI := by
  subst eI
  refine LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_)) ?_
  · change IsZero H.I H.eqn (x.2.1, x.2.2) ↔ IsZero H.I (sphereEqn c) (x.2.1, x.2.2)
    simp only [IsZero, e]
  · intro q hq hq'
    refine congrArg (sphereLabel c m) (Subtype.ext ?_)
    have hg : H.gaussVector (Equation.point q.1 q.2) = (4 : ℝ) • sphereDirection q.1 :=
      WithLp.ofLp_injective 2 (funext fun i ↦ by
        simp only [gaussVector, gradient_congr_slice H.contDiff_eqn contDiff_sphereEqn
          (fun y ↦ e y q.2), Equation.point, gradient_sphereEqn]
        simp [sphereDirection, radiusIndex, sphereAxis]
        ring)
    have h1 := mem_sphere_zero_iff_norm.1 (sphereDirection_mem (I := H.I) (s := q.2) (v := q.1) hq')
    change ‖H.gaussVector (Equation.point q.1 q.2)‖⁻¹ • H.gaussVector (Equation.point q.1 q.2) =
      sphereDirection q.1
    rw [hg, norm_smul, h1, smul_smul]
    norm_num

variable {c m : ℕ}

/-- The weight one is one. -/
theorem blendWeight_one {l : ℕ} (s : ExtSimplex l) :
    blendWeight (fun _ : Fin (l + 1) ↦ (1 : ℝ)) s.1 = 1 := by
  rw [blendWeight, show ∑ i, s.1 i * 1 = 1 by simpa using s.2, Real.smoothTransition.one]

/-- The bowl of the round sphere has its equation. -/
theorem eqn_hemisphereBowl (y : Fin (c + 1 + (m + 1)) → ℝ) (s : ExtSimplex 0) :
    (hemisphereBowl).eqn c m (y, s.1) = sphereEqn c (y, s.1) := by
  have hw := blendWeight_one s
  simp only [Bowl.eqn, blendBowl, hw, sphereEqn, bowlAxis, spaceAxis, timeAxis,
    Fin.sum_univ_castSucc]
  ring

/-- The windows of the corner of the hemisphere. -/
theorem blendWindows_one (i : Fin (c + 1 + (m + 1))) (n) (s : ExtSimplex 0) :
    (blendWindows c m (fun _ ↦ 1) i).a n s = hemisphereMark (c + m) i n - 1 / 4 ∧
      (blendWindows c m (fun _ ↦ 1) i).b n s = hemisphereMark (c + m) i n + 1 / 4 := by
  simp only [blendWindows, IntSimplex.conv, hemisphereWindows]
  rw [show Real.smoothTransition (ExtSimplex.affine (fun _ ↦ 1) s) = 1 from blendWeight_one s]
  constructor <;> ring

variable (c m)

/-- **The square of the corner of the hemisphere.** -/
def halfSquare : ((halfPlane c (m + 1)).obj (op (DualPart.cellIndex 1 1))) _⦋0⦌ :=
  Bowl.tangle (isClearAt_blendBowl (c := c) (m := m + 1) (fun _ ↦ 1) squareFace squareFace_mem)

/-- The top triangle is in the corner. -/
theorem topTriangle_mem : labelledFace topTriangle ∈ pairCorner :=
  DualPart.pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))

/-- **The triangle of the corner of the hemisphere.** -/
def halfTriangle : ((halfPlane c (m + 1)).obj (op (DualPart.cellIndex 2 0))) _⦋0⦌ :=
  Bowl.tangle (isClearAt_blendBowl (c := c) (m := m + 1) (fun _ ↦ 1) topTriangle topTriangle_mem)

/-- The square of the hemisphere's corner. -/
theorem capBox_hemisphereCorner :
    capBox (mapSpace.ofHom (hemisphereCorner c (m + 1))) = halfSquare c m :=
  pairValue_member (s := pairCorner) (fun x ↦ isClearAt_blendBowl _ x.1 x.2) _ _ _

/-- Its triangle. -/
theorem capTop_hemisphereCorner :
    capTop (mapSpace.ofHom (hemisphereCorner c (m + 1))) = halfTriangle c m :=
  pairValue_member (s := pairCorner) (fun x ↦ isClearAt_blendBowl _ x.1 x.2) _ _ _

/-- **The square is the lower half**, read in one more direction. -/
theorem map_lowerElement_halfSquare
    (a : op ((planeIndex (c + 1 + m + 1)).obj (DualPart.cellIndex 1 0)) ≅
      (appendZeroFunctor (c + 1 + m + 2) 1).op.obj
        (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1)))) :
    ((forgetTime (c + 1) (m + 2) ⋙ (halfSub c (m + 2) (southPole (m + 2))).toDiagram).map
        a.hom).app (op ⦋0⦌) (lowerElement c (m + 1)) =
      ((halfSub c (m + 2) (southPole (m + 2))).toDiagram.map
        ((appendInitAdjunction (c + 1 + m + 2)).unit.app _)).app (op ⦋0⦌) (halfSquare c m) := by
  refine Subtype.ext ?_
  refine (LabelledSimplex.reindex_comp _ _ _).trans ((reindex_splitSphere _).trans
    (Eq.trans ?_ (Bowl.reindex_simplex _ _).symm))
  refine (Equation.gaussSimplex_eq_sphereSimplex _ ?_ ?_ _).symm
  · exact fun y s ↦ eqn_hemisphereBowl y s
  have hF : ∀ r (y : Fin ((DualPart.cellIndex 1 1 r).len + 1)),
      ((squareFace.unop r).toOrderHom y : ℕ) =
        (![fun y ↦ 2 * y + 1, fun y ↦ y] : Fin 2 → ℕ → ℕ) r y := by
    intro r y
    fin_cases r <;> fin_cases y <;> rfl
  funext i
  have hmark : ∀ y, hemisphereMark (c + (m + 1)) i (((planeIndex (c + 1 + m)).map squareFace.unop
        i).toOrderHom ((((appendInitAdjunction (c + 1 + m + 2)).unit.app
          (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1)))).unop i).toOrderHom y)) =
      splitMark c (m + 2) i (splitSelect 0 (sliceCell_fits c (m + 1)
        (a := 1) (b := 0) (by omega)) i ((a.hom.unop i.castSucc).toOrderHom y)) := by
    intro y
    have := i.is_lt
    have hy : (y : ℕ) < ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1) i).len + 1 :=
      (toOrderHom_unit _ _ i y).symm.trans_lt (Fin.is_lt _)
    rw [len_planeIndex] at hy
    change (y : ℕ) < (if (i : ℕ) < c + 1 + m then 1 else if (i : ℕ) = c + 1 + m then 1 else 1) + 1
      at hy
    simp only [ite_self] at hy
    have hs : (splitSelect 0 (sliceCell_fits c (m + 1) (a := 1) (b := 0) (by omega)) i
        ((a.hom.unop i.castSucc).toOrderHom y) : ℕ) = y := by
      change ((a.hom.unop i.castSucc).toOrderHom y : ℕ) + _ = _
      exact (congrArg (· + _) (toOrderHom_unop_iso a i.castSucc y)).trans (by simp)
    simp only [splitMark, hemisphereMark, hs, planeIndex_map_values squareFace.unop _ hF,
      toOrderHom_unit]
    obtain h' | h' : (y : ℕ) = 0 ∨ (y : ℕ) = 1 := by omega
    all_goals
      simp only [splitCount, h']
      split_ifs <;> first | omega | norm_num
  refine IntSimplex.ext (funext fun y ↦ funext fun s ↦ ?_) (funext fun y ↦ funext fun s ↦ ?_)
  · exact (blendWindows_one i _ s).1.trans (congrArg (· - _) (hmark y))
  · exact (blendWindows_one i _ s).2.trans (congrArg (· + _) (hmark y))

/-- **The triangle is the doubly split middle face.** -/
theorem halfTriangle_eq :
    halfTriangle c m = ((Sub.homOfLE (bandSub_le_south (c := c) (m := m + 1 + 1))).app _).app
      (op ⦋0⦌) (triangleElement c m) := by
  refine Subtype.ext ?_
  refine Equation.gaussSimplex_eq_sphereSimplex _ eqn_hemisphereBowl ?_
    ((isTriangleCount_succ c m).isPlacedSphere 0)
  have hF : ∀ r (y : Fin ((DualPart.cellIndex 2 0 r).len + 1)),
      ((topTriangle.unop r).toOrderHom y : ℕ) =
        (![fun y ↦ y + 1, fun _ ↦ 1] : Fin 2 → ℕ → ℕ) r y := by
    intro r y
    fin_cases r <;> fin_cases y <;> rfl
  funext i
  have hmark : ∀ y, hemisphereMark (c + (m + 1)) i
      (((planeIndex (c + 1 + m)).map topTriangle.unop i).toOrderHom y) =
        centredMark ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 2 0) i).len y := by
    intro y
    have := i.is_lt
    have hy := y.is_lt
    have hlen := len_planeIndex (c + 1 + m) (DualPart.cellIndex 2 0) i
    change _ = if (i : ℕ) < c + 1 + m then 1 else if (i : ℕ) = c + 1 + m then 2 else 0 at hlen
    simp only [centredMark, hemisphereMark, planeIndex_map_values topTriangle.unop _ hF]
    replace hy : (y : ℕ) < (if (i : ℕ) < c + 1 + m then 1 else if (i : ℕ) = c + 1 + m then 2
        else 0) + 1 := hy.trans_eq (congrArg (· + 1) hlen)
    generalize (y : ℕ) = n at hy ⊢
    rw [hlen]
    obtain h' | h' | h' : n = 0 ∨ n = 1 ∨ n = 2 := by
      split_ifs at hy <;> omega
    all_goals
      split_ifs at hy ⊢ <;> first | omega | norm_num [h']
  refine IntSimplex.ext (funext fun y ↦ funext fun s ↦ ?_) (funext fun y ↦ funext fun s ↦ ?_)
  · exact (blendWindows_one i _ s).1.trans (congrArg (· - _) (hmark y))
  · exact (blendWindows_one i _ s).2.trans (congrArg (· + _) (hmark y))


variable {c m}

/-- **A corner with the values of the hemisphere's** under a map out of the lower half is, up to a
path, the image of the corner of a birth. -/
theorem π₀_mk_eq_regionCorner_halfBirth {T : Local.Diagram (c + 1 + m + 2)}
    (φ : (halfSub c (m + 2) (southPole (m + 2))).toDiagram ⟶ T)
    (v : (mapSpace (shape pairCorner).toDiagram (plane (c + 1 + m) T)) _⦋0⦌)
    (hs : capBox v = ((φ.app _).app (op ⦋0⦌) (halfSquare c m)))
    (ht : capTop v = ((φ.app _).app (op ⦋0⦌) (halfTriangle c m))) :
    SSet.π₀.mk v = SSet.π₀.mk (regionCorner (mapSpace.ofHom
      (halfBirth c (m + 1) ≫ Functor.whiskerLeft (planeIndex (c + 1 + m)).op φ))) := by
  have e : v = mapSpace.ofHom
      (hemisphereCorner c (m + 1) ≫ Functor.whiskerLeft (planeIndex (c + 1 + m)).op φ) := by
    have e₁ : capBox (mapSpace.ofHom
        (hemisphereCorner c (m + 1) ≫ Functor.whiskerLeft (planeIndex (c + 1 + m)).op φ)) =
        (φ.app _).app (op ⦋0⦌) (halfSquare c m) :=
      (pairValue_ofHom_comp _ _ _ _ _).trans
        (congrArg (fun z ↦ (φ.app _).app (op ⦋0⦌) z) (capBox_hemisphereCorner c m))
    have e₂ : capTop (mapSpace.ofHom
        (hemisphereCorner c (m + 1) ≫ Functor.whiskerLeft (planeIndex (c + 1 + m)).op φ)) =
        (φ.app _).app (op ⦋0⦌) (halfTriangle c m) :=
      (pairValue_ofHom_comp _ _ _ _ _).trans
        (congrArg (fun z ↦ (φ.app _).app (op ⦋0⦌) z) (capTop_hemisphereCorner c m))
    exact Types.ext_of_isPullback ((isPullback_capBox_capTop _).map
        ((evaluation _ _).obj (op ⦋0⦌)))
      ((faceEval_app_zero _ _ _).trans ((hs.trans e₁.symm).trans (faceEval_app_zero _ _ _).symm))
      ((faceEval_app_zero _ _ _).trans ((ht.trans e₂.symm).trans (faceEval_app_zero _ _ _).symm))
  have hk := π₀_mk_hemisphereCorner (c := c) (m := m + 1)
  refine (congrArg SSet.π₀.mk e).trans ?_
  simp only [regionCorner, oldData, toCorner, mapSpace.precomp_ofHom, ← Category.assoc] at hk ⊢
  exact mapSpace.π₀_mk_ofHom_comp_right hk _

end TangleGeneral.Values

end
