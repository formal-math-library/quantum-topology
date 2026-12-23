/-
Markings moved along edges of the levels below a marked part.
-/
import Canon.Lemmas.InfinityCat.KanFibrewise
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellMarks

/-!
# Markings moved along edges

The projection of a marked part is a fibration, so a point of it moves to any point below in the
component of its image, along any edge to the image. The markings of the faces of the new point
are then the starts of the lifts of the faces of the edge which end at the markings of the old
one.

## Main definitions and results

* `BraidedDualizability.FramedPart.exists_edge_of_fibration_target`: lifts with a given end.
* `BraidedDualizability.FramedPart.pathStart`, `app_pathStart`, `pathStart_natural`: the start of
  the lift of an edge along a covering.
* `BraidedDualizability.FramedPart.exists_edge_pathStart`: along an edge of paths.
* `BraidedDualizability.FramedPart.fibration_markedPartι`
* `BraidedDualizability.FramedPart.exists_cellMark_of_edge`: moving a marked point along an edge.
* `BraidedDualizability.FramedPart.pathStart_cellMark_map`: moved markings are natural.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra
  SSet.modelCategoryQuillen

noncomputable section

namespace BraidedDualizability.FramedPart

/-- A Kan fibration lifts an edge of the base with a given lift of its end. -/
theorem exists_edge_of_fibration_target {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (c : E _⦋0⦌)
    (w : B _⦋1⦌) (hw : B.δ 0 w = p.app _ c) :
    ∃ W : E _⦋1⦌, E.δ 0 W = c ∧ p.app _ W = w := by
  let f : ∀ (j : Fin 2) (_ : j ≠ 1), Δ[0] ⟶ E := fun _ _ => SSet.yonedaEquiv.symm c
  have hf : SSet.horn.IsCompatible f := trivial
  obtain ⟨φ, hφ, hφp⟩ := hf.exists_lift p (SSet.yonedaEquiv.symm w) (by
    intro j hj
    obtain rfl : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd rfl hj
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hw]
    exact (SSet.yonedaEquiv_symm_comp _ _))
  refine ⟨SSet.yonedaEquiv φ, ?_, ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ 0 (by decide)]
    exact Equiv.apply_symm_apply _ _
  · rw [← SSet.yonedaEquiv_comp, hφp, Equiv.apply_symm_apply]

section Covering

variable {M Z M' Z' : SSet.{u}} {π : M ⟶ Z}

/-- The start of the lift of an edge with a given lift of its end. -/
def pathStart (hπ : IsCovering π) (γ : Z _⦋1⦌) (m : M _⦋0⦌)
    (h : π.app (op ⦋0⦌) m = Z.δ 0 γ) : M _⦋0⦌ :=
  M.δ 1 (hπ (SimplexCategory.δ (0 : Fin 2)).op γ m h).choose

variable (hπ : IsCovering π) {γ : Z _⦋1⦌} {m : M _⦋0⦌} (h : π.app (op ⦋0⦌) m = Z.δ 0 γ)

/-- The start of the lift lies over the start. -/
theorem app_pathStart : π.app (op ⦋0⦌) (pathStart hπ γ m h) = Z.δ 1 γ :=
  (SSet.δ_naturality_apply π 1 _).trans
    (congrArg (Z.δ 1) (hπ (SimplexCategory.δ (0 : Fin 2)).op γ m h).choose_spec.1.1)

/-- Any edge over the edge with the given end starts at the start of the lift. -/
theorem pathStart_eq {s : M _⦋1⦌} (h₁ : π.app (op ⦋1⦌) s = γ) (h₀ : M.δ 0 s = m) :
    pathStart hπ γ m h = M.δ 1 s :=
  congrArg (M.δ 1)
    ((hπ (SimplexCategory.δ (0 : Fin 2)).op γ m h).choose_spec.2 s ⟨h₁, h₀⟩).symm

/-- The start depends only on the edge and the given lift. -/
theorem pathStart_congr {γ' : Z _⦋1⦌} {m' : M _⦋0⦌} (eγ : γ = γ') (em : m = m')
    (h' : π.app (op ⦋0⦌) m' = Z.δ 0 γ') : pathStart hπ γ m h = pathStart hπ γ' m' h' := by
  subst eγ em
  rfl

/-- **Starts of lifts are natural.** -/
theorem pathStart_natural {π' : M' ⟶ Z'} (hπ' : IsCovering π') (f : Z ⟶ Z') (μ : M ⟶ M')
    (w : μ ≫ π' = π ≫ f)
    (h' : π'.app (op ⦋0⦌) (μ.app (op ⦋0⦌) m) = Z'.δ 0 (f.app (op ⦋1⦌) γ)) :
    pathStart hπ' (f.app (op ⦋1⦌) γ) (μ.app (op ⦋0⦌) m) h' =
      μ.app (op ⦋0⦌) (pathStart hπ γ m h) := by
  obtain ⟨h₁, h₀⟩ := (hπ (SimplexCategory.δ (0 : Fin 2)).op γ m h).choose_spec.1
  refine (pathStart_eq hπ' h' (s := μ.app _ (hπ (SimplexCategory.δ (0 : Fin 2)).op γ m h).choose)
    ?_ ?_).trans (SSet.δ_naturality_apply μ 1 _).symm
  · rw [← NatTrans.comp_app_apply, w, NatTrans.comp_app_apply, h₁]
  · exact (SSet.δ_naturality_apply μ 0 _).symm.trans (congrArg (μ.app _) h₀)

omit h

include hπ in
/-- **Starts of lifts along an edge of paths.** When paths end, along an edge of them, at the
image of an edge of the covering, the starts of their lifts are the ends of an edge over the edge
of starts. -/
theorem exists_edge_pathStart {T : SSet.{u}} (Q : T ⟶ pathSpace Z) (E : T _⦋1⦌) {s : M _⦋1⦌}
    (hs : π.app (op ⦋1⦌) s = (Q ≫ pathSpace.ev Z 1).app (op ⦋1⦌) E) :
    ∃ r : M _⦋1⦌, π.app (op ⦋1⦌) r = (Q ≫ pathSpace.ev Z 0).app (op ⦋1⦌) E ∧
      ∀ (i : Fin 2) (γ : Z _⦋1⦌) (h : π.app (op ⦋0⦌) (M.δ i s) = Z.δ 0 γ),
        γ = prismSimplex Q (𝟙 ⦋1⦌) (T.σ 0 (T.δ i E)) →
          M.δ i r = pathStart hπ γ (M.δ i s) h := by
  let t : Δ[1] ⟶ T := SSet.yonedaEquiv.symm E
  let g : Δ[1] ⟶ M := SSet.yonedaEquiv.symm s
  let ι : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have ht : t.app (op ⦋1⦌) ι = E :=
    (SSet.yonedaEquiv_comp _ t).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp t)).trans (Equiv.apply_symm_apply _ _))
  have hg : g.app (op ⦋1⦌) ι = s :=
    (SSet.yonedaEquiv_comp _ g).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp g)).trans (Equiv.apply_symm_apply _ _))
  have w : (t ≫ Q) ≫ pathSpace.ev Z 1 = g ≫ π := SSet.yonedaEquiv.injective (by
    rw [Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hs])
  obtain ⟨r, hr, h₁, h₀⟩ := exists_edge_liftStart hπ w ι
  have hend : ∀ (i : Fin 2) (γ : Z _⦋1⦌) (h : π.app (op ⦋0⦌) (M.δ i s) = Z.δ 0 γ),
      γ = prismSimplex Q (𝟙 ⦋1⦌) (T.σ 0 (T.δ i E)) →
        liftStart hπ w ((Δ[1] : SSet.{u}).δ i ι) = pathStart hπ γ (M.δ i s) h := by
    intro i γ h eγ
    obtain ⟨a₁, a₀⟩ := (hπ (SimplexCategory.δ (0 : Fin 2)).op γ (M.δ i s) h).choose_spec.1
    refine liftStart_eq hπ w ?_ ?_
    · refine a₁.trans (eγ.trans ?_)
      rw [← prismSimplex_map, ← ht, ← SSet.δ_naturality_apply, ← SSet.σ_naturality_apply]
    · refine a₀.trans ?_
      rw [SSet.δ_naturality_apply, hg]
  refine ⟨r, hr.trans ?_, fun i γ h eγ => ?_⟩
  · rw [Category.assoc, NatTrans.comp_app_apply, ht]
  · fin_cases i
    · exact h₀.trans (hend 0 γ h eγ)
    · exact h₁.trans (hend 1 γ h eγ)

end Covering

variable {n : ℕ} {J : Type w} [Category.{v} J] {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {p : M ⟶ rowObjects B}
  (hp : ∀ x, IsCovering (p.app x)) {j : J} {K : Fin (n + 2) → SimplexCategory}

include hp in
/-- The projection of a marked part is a Kan fibration. -/
theorem fibration_markedPartι (hB : ∀ L, SSet.KanComplex ((B.obj j).obj L)) :
    Fibration (((markedPartι B p).app j).app (op K)) := by
  have kR : ∀ a L, SSet.KanComplex (((rows B).obj (j, a)).obj L) := fun a L =>
    hB (op ((consFunctor (n + 1)).obj (a.unop, L.unop)))
  have : SSet.KanComplex ((rowObjects B).obj (j, op (K 0))) := kR _ _
  have := (hp (j, op (K 0))).kanComplex
  have := kanComplex_vertexPower (op (K 1)) (M.obj (j, op (K 0)))
  have : SSet.KanComplex (((((splitFirst n).obj ((rows B).obj (j, op (K 0)))).obj (op ⦋0⦌))).obj
      (op fun l : Fin n => K l.succ.succ)) := kR _ _
  have := kanComplex_vertexPower (op (K 1))
    (((((splitFirst n).obj ((rows B).obj (j, op (K 0)))).obj (op ⦋0⦌))).obj
      (op fun l : Fin n => K l.succ.succ))
  rw [markedPartι_app_app]
  have hf := fibration_hoPullback_fst
    (vertexLegAt (rows B) (j, op (K 0)) (op (K 1)) (op fun l : Fin n => K l.succ.succ))
    ((vertexPower.obj (op (K 1))).map
      (markAt (rows B) p (j, op (K 0)) (op fun l : Fin n => K l.succ.succ)))
  refine (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.comp_mem _ _ _
    ((SSet.modelCategoryQuillen.fibration_iff _).1 hf) (MorphismProperty.comp_mem _ _ _
    (@MorphismProperty.of_isIso _ _ _ _ _ _ _ _
      (@Functor.map_isIso _ _ _ _ _ _ _ _ (@isIso_op _ _ _ _ _ (isIso_relabelFirst n _))))
    (@MorphismProperty.of_isIso _ _ _ _ _ _ _ _
      (@Functor.map_isIso _ _ _ _ _ _ _ _ (@isIso_op _ _ _ _ _ (isIso_relabelFirst (n + 1) K))))))

/-- The marking of a face lies over the end of the face of an edge to the point. -/
theorem app_cellMark_eq_δ {c : (((markedPart B p).obj j).obj (op K)) _⦋0⦌}
    {γ : ((B.obj j).obj (op K)) _⦋1⦌}
    (hγ : ((B.obj j).obj (op K)).δ 0 γ = (((markedPartι B p).app j).app (op K)).app (op ⦋0⦌) c)
    (v : Fin ((K 1).len + 1)) :
    (p.app (j, op (K 0))).app (op ⦋0⦌) (cellMark hp c v) =
      ((rowObjects B).obj (j, op (K 0))).δ 0
        (((B.obj j).map (markFace K v).op).app (op ⦋1⦌) γ) :=
  (app_cellMark hp c v).trans (Eq.trans
    (congrArg (((B.obj j).map (markFace K v).op).app (op ⦋0⦌)) hγ.symm)
    (SSet.δ_naturality_apply ((B.obj j).map (markFace K v).op) 0 γ))

/-- **A marked point moves along an edge to its image.** The new point lies exactly over the
start, in the component of the old one, and its markings are the starts of the lifted faces of
the edge. -/
theorem exists_cellMark_of_edge (hB : ∀ L, SSet.KanComplex ((B.obj j).obj L))
    (c : (((markedPart B p).obj j).obj (op K)) _⦋0⦌) (γ : ((B.obj j).obj (op K)) _⦋1⦌)
    (hγ : ((B.obj j).obj (op K)).δ 0 γ = (((markedPartι B p).app j).app (op K)).app (op ⦋0⦌) c) :
    ∃ c', (((markedPartι B p).app j).app (op K)).app (op ⦋0⦌) c' =
        ((B.obj j).obj (op K)).δ 1 γ ∧
      SSet.π₀.mk c' = SSet.π₀.mk c ∧
      ∀ v, cellMark hp c' v = pathStart (hp (j, op (K 0)))
        (((B.obj j).map (markFace K v).op).app (op ⦋1⦌) γ) (cellMark hp c v)
        (app_cellMark_eq_δ hp hγ v) := by
  have := fibration_markedPartι hp (K := K) hB
  obtain ⟨W, hW₀, hW⟩ :=
    exists_edge_of_fibration_target (((markedPartι B p).app j).app (op K)) c γ hγ
  refine ⟨(((markedPart B p).obj j).obj (op K)).δ 1 W,
    (SSet.δ_naturality_apply _ 1 W).trans (congrArg _ hW),
    SSet.π₀.sound (SSet.Edge.mk W rfl hW₀), fun v => ?_⟩
  obtain ⟨s, hs, hs₁, hs₀⟩ := exists_cellMark_edge hp W v
  refine hs₁.symm.trans (pathStart_eq (hp (j, op (K 0))) _ ?_ ?_).symm
  · exact hs.trans (congrArg (((B.obj j).map (markFace K v).op).app (op ⦋1⦌)) hW)
  · exact hs₀.trans (congrArg (fun t => cellMark hp t v) hW₀)

/-- The faces at the vertices are natural in the index. -/
theorem map_markFace {K' : Fin (n + 2) → SimplexCategory} (f : K' ⟶ K)
    (v' : Fin ((K' 1).len + 1))
    (hf : ∀ l : Fin n, zeroVertex (fun l : Fin n => K' l.succ.succ) l ≫ f l.succ.succ =
      zeroVertex (fun l : Fin n => K l.succ.succ) l) :
    (B.obj j).map f.op ≫ (B.obj j).map (markFace K' v').op =
      (B.obj j).map (markFace K ((f 1).toOrderHom v')).op ≫
        (rowObjects B).map (Prod.mkHom (𝟙 j) (f 0).op) := by
  refine Eq.trans ?_ (b := (B.obj j).map (markFace K ((f 1).toOrderHom v')).op ≫
    (B.obj j).map ((consFunctor (n + 1)).map
      (Prod.mkHom (f 0) (𝟙 ((consFunctor n).obj (⦋0⦌, zeroIndex n))))).op) ?_
  · rw [← (B.obj j).map_comp, ← (B.obj j).map_comp, ← op_comp, ← op_comp]
    refine congrArg (fun t => (B.obj j).map (Quiver.Hom.op t)) (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun l => ?_) i) i
    · show 𝟙 (K' 0) ≫ f 0 = f 0 ≫ 𝟙 (K 0)
      simp
    · show SimplexCategory.const ⦋0⦌ (K' 1) v' ≫ f 1 =
        𝟙 ⦋0⦌ ≫ SimplexCategory.const ⦋0⦌ (K 1) ((f 1).toOrderHom v')
      rw [SimplexCategory.const_comp, Category.id_comp]
    · show zeroVertex (fun l : Fin n => K' l.succ.succ) l ≫ f l.succ.succ =
        𝟙 _ ≫ zeroVertex (fun l : Fin n => K l.succ.succ) l
      rw [Category.id_comp, hf]
  · refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (congrArg
      (fun t => NatTrans.app t (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))))
      (show ((splitFirst (n + 1)).obj (B.obj j)).map (f 0).op = (rows B).map
        (Prod.mkHom (𝟙 j) (f 0).op) by simp [rows]))
    rfl

/-- **Moved markings are natural in the index.** -/
theorem pathStart_cellMark_map {K' : Fin (n + 2) → SimplexCategory} (f : K' ⟶ K)
    (v' : Fin ((K' 1).len + 1))
    (hf : ∀ l : Fin n, zeroVertex (fun l : Fin n => K' l.succ.succ) l ≫ f l.succ.succ =
      zeroVertex (fun l : Fin n => K l.succ.succ) l)
    {c : (((markedPart B p).obj j).obj (op K)) _⦋0⦌} {γ : ((B.obj j).obj (op K)) _⦋1⦌}
    (hγ : ((B.obj j).obj (op K)).δ 0 γ = (((markedPartι B p).app j).app (op K)).app (op ⦋0⦌) c)
    {c' : (((markedPart B p).obj j).obj (op K')) _⦋0⦌} {γ' : ((B.obj j).obj (op K')) _⦋1⦌}
    (hc : c' = (((markedPart B p).obj j).map f.op).app (op ⦋0⦌) c)
    (hg : γ' = ((B.obj j).map f.op).app (op ⦋1⦌) γ)
    (h' : (p.app (j, op (K' 0))).app (op ⦋0⦌) (cellMark hp c' v') =
      ((rowObjects B).obj (j, op (K' 0))).δ 0
        (((B.obj j).map (markFace K' v').op).app (op ⦋1⦌) γ')) :
    pathStart (hp (j, op (K' 0))) (((B.obj j).map (markFace K' v').op).app (op ⦋1⦌) γ')
        (cellMark hp c' v') h' =
      (M.map (Prod.mkHom (𝟙 j) (f 0).op)).app (op ⦋0⦌)
        (pathStart (hp (j, op (K 0)))
          (((B.obj j).map (markFace K ((f 1).toOrderHom v')).op).app (op ⦋1⦌) γ)
          (cellMark hp c ((f 1).toOrderHom v')) (app_cellMark_eq_δ hp hγ _)) := by
  subst hg
  have em : cellMark hp c' v' =
      (M.map (Prod.mkHom (𝟙 j) (f 0).op)).app (op ⦋0⦌)
        (cellMark hp c ((f 1).toOrderHom v')) := by
    refine Eq.trans (congrArg (fun t => cellMark hp t v') (hc.trans ?_))
      (cellMark_map hp (𝟙 j) f v' hf c)
    rw [(markedPart B p).map_id]
    rfl
  have eγ := congrArg (fun t => t.app (op ⦋1⦌) γ) (map_markFace (B := B) (j := j) f v' hf)
  have h'' := (congrArg ((p.app (j, op (K' 0))).app (op ⦋0⦌)) em).symm.trans
    (h'.trans (congrArg _ eγ))
  exact (pathStart_congr (hp (j, op (K' 0))) h' eγ em h'').trans
    (pathStart_natural _ _ (hp (j, op (K' 0))) _ _
      (p.naturality (Prod.mkHom (𝟙 j) (f 0).op)) h'')

end BraidedDualizability.FramedPart

end
