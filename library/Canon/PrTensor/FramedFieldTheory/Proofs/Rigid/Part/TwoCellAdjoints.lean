/-
Adjoints of the 2-cells of a part over `RigidBrTens`.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ArrowAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.ThreeValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.AdjointTwo

/-!
# Adjoints of the 2-cells of a part over `RigidBrTens`

Every 2-cell of a part over the pointed space lies over an arrow between arrows between new
objects. There its class is good for pointings of its two ends, so it has both adjoint classes,
again good; these come from arrows of the part, and the part is full and injective on cells.

## Main results

* `BraidedDualizability.FramedPart.admitsAdjointCells_succ_of_maps`
* `BraidedDualizability.RigidField.admitsAdjointCells_one_of_pointed_map`
* `BraidedDualizability.RigidField.admitsAdjointCells_two_of_repointed`
* `BraidedDualizability.RigidField.admitsAdjointCells_two_rigidPart`

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras

namespace BraidedDualizability.FramedPart

open Reading

/-- Components that agree below give a point of the homotopy fibre product over a chosen point
of the second factor. -/
theorem exists_hoPullback_point_snd {A B C : SSet.{u}} [SSet.KanComplex C] (f : A ⟶ C) (g : B ⟶ C)
    {a : A _⦋0⦌} {b : B _⦋0⦌}
    (h : SSet.π₀.mk (f.app (op ⦋0⦌) a) = SSet.π₀.mk (g.app (op ⦋0⦌) b)) :
    ∃ z : (hoPullback f g) _⦋0⦌, (hoPullback.snd f g).app (op ⦋0⦌) z = b := by
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge _ _).2 (nonempty_edge_of_π₀_mk_eq C h)
  refine ⟨SSet.yonedaEquiv (hoPullback.mk (SSet.const a) (SSet.const b) c
    (by rw [SSet.const_comp, h₀]) (by rw [SSet.const_comp, h₁])), ?_⟩
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _)).trans (SSet.yonedaEquiv_const b))

/-- **One degree up, along maps.** Adjoints for the `j`-cells of spaces mapping to the level `1`
of the first direction, which reach every cell, give adjoints for the `(j + 1)`-cells. -/
theorem admitsAdjointCells_succ_of_maps {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {j : ℕ}
    (hj : 0 < j)
    (h : ∀ p : ((X.curry _⦋1⦌).obj (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
      ∃ (Y : NUpleSimplicialSpace.{u} n) (f : Y ⟶ X.curry _⦋1⦌)
        (z : (Y.obj (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌),
        AdmitsAdjointCells (Y.cells j) ∧
          SSet.π₀.mk ((f.app _).app (op ⦋0⦌) z) = SSet.π₀.mk p) :
    AdmitsAdjointCells (X.cells (j + 1)) := by
  intro c
  let m := (levelOneIndexIso j n hj).app (⦋1⦌, ⦋0⦌)
  obtain ⟨Y, f, z, hY, hz⟩ := h ((X.map m.hom.op).app (op ⦋0⦌) c)
  refine (((hY z).map (Bridge.cellsMap j f)).map (levelOneCellsMap hj X)).congr ?_
  refine Eq.trans ((SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ (X.map m.inv.op)) hz).trans (SSet.mapπ₀_mk _ _)))
    (congrArg SSet.π₀.mk ?_)
  refine (map_app_map_app X m.hom m.inv c).trans ?_
  rw [m.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- **Adjoint classes of arrows of a part.** Along a map into a complete space, full and
injective on cells, the 1-cells have adjoints up to paths when the class below of every arrow has
both adjoint classes among those of arrows. -/
theorem admitsAdjointCells_one_of_isAdjointPair {n : ℕ} {X X' : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) (hX' : IsNFoldSegal X') (F : X' ⟶ X)
    (hinj : InjectiveOnCells (Bridge.cellsMap 1 F)) (hfull : FullOnCells (Bridge.cellsMap 1 F))
    (h : ∀ (x y : X'.Obj) (d : (X'.homSpace x y).Obj),
      (∃ d', IsAdjointPair hX (hoCat.homMk (objMap (homSpaceMap F x y) d))
        (hoCat.homMk (objMap (homSpaceMap F y x) d'))) ∧
      ∃ d', IsAdjointPair hX (hoCat.homMk (objMap (homSpaceMap F y x) d'))
        (hoCat.homMk (objMap (homSpaceMap F x y) d))) :
    AdmitsAdjointCells (X'.cells 1) := by
  refine admitsAdjointCells_one_of_markedHom hX hX' F hinj hfull fun x y d => ?_
  obtain ⟨⟨d', s, t, hs, ht, ⟨adj⟩⟩, e', s', t', hs', ht', ⟨adj'⟩⟩ := h x y d
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hX hs
  obtain ⟨j⟩ := nonempty_iso_of_homMk_eq hX ht
  obtain ⟨i'⟩ := nonempty_iso_of_homMk_eq hX hs'
  obtain ⟨j'⟩ := nonempty_iso_of_homMk_eq hX ht'
  exact ⟨⟨d', ⟨(adj.ofIsoLeft ((markedHom hX _ _).mapIso i)).ofIsoRight
      ((markedHom hX _ _).mapIso j)⟩⟩,
    e', ⟨(adj'.ofIsoLeft ((markedHom hX _ _).mapIso i')).ofIsoRight
      ((markedHom hX _ _).mapIso j')⟩⟩

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} [∀ x y, (C₀.hom x y).EssSurj]
  {x y : (A.obj (1 : ℕ)).Obj} {q : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj x}
  {r : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj y}
  {W : NUpleSimplicialSpace.{v} 3} (F : W ⟶ (A.obj (1 : ℕ)).homSpace x y)
  (pointing : ∀ a : W.Obj, r ⟶ q ≫ (C₀.hom x y).obj (hoCat.mk (objMap F a)))

/-- **Adjoints of good arrows between pointed arrows.** -/
theorem admitsAdjointCells_one_of_pointed_map (hR : R.IsRigidBrTens)
    (hC : Closed P C₀ R)
    (hq : IsPoint P C₀ R q) (hW : IsNFoldSegal W)
    (hinj : InjectiveOnCells (Bridge.cellsMap 1 F)) (hfull : FullOnCells (Bridge.cellsMap 1 F))
    (hgood : ∀ (a b : W.Obj) (d : (W.homSpace a b).Obj),
      IsGood P C₀ R (pointing a) (pointing b)
        (q ◁ (C₀.hom x y).map (hoCat.homMk (objMap (homSpaceMap F a b) d))))
    (hlift : ∀ (a b : W.Obj) (φ : hoCat.mk (objMap F a) ⟶ hoCat.mk (objMap F b)),
      IsGood P C₀ R (pointing a) (pointing b)
          (q ◁ (C₀.hom x y).map φ) →
        ∃ d : (W.homSpace a b).Obj, hoCat.homMk (objMap (homSpaceMap F a b) d) = φ) :
    AdmitsAdjointCells (W.cells 1) := by
  refine admitsAdjointCells_one_of_isAdjointPair
    (isCompleteNFoldSegal_homSpace P.complete x y) hW F hinj hfull fun a b d => ?_
  obtain ⟨⟨ψ, hg, hp⟩, ψ', hg', hp'⟩ := hC.exists_isGood_isAdjointPair hR hq (hgood a b d)
  obtain ⟨d', hd'⟩ := hlift b a ψ hg
  obtain ⟨e', he'⟩ := hlift b a ψ' hg'
  exact ⟨⟨d', hd' ▸ hp⟩, e', he' ▸ hp'⟩

section Repointed

variable {Q : SegalGamma ⥤ SSet.{v}} (γ : Q ⟶ A ⋙ objectSpace (2 + 1))
  {D : NUpleSimplicialSpace.{v} 4} (G : D ⟶ (repointed (n := 2 + 1) A γ).obj (1 : ℕ))
  (Φ : ∀ q : Fin 2 → (Q.obj (1 : ℕ)) _⦋0⦌,
    (A.obj (1 : ℕ)).homSpace (markedEnd γ (1 : ℕ) (q 0)) (markedEnd γ (1 : ℕ) (q 1)) ⟶
      ((repointed (n := 2 + 1) A γ).obj (1 : ℕ)).curry (n := 3) _⦋1⦌)

/-- **Adjoints of 2-cells over a change of objects.** -/
theorem admitsAdjointCells_two_of_repointed (hR : R.IsRigidBrTens)
    (hC : Closed P C₀ R)
    (hB : IsNFoldSegal ((repointed (n := 2 + 1) A γ).obj (1 : ℕ))) (hD : IsNFoldSegal D)
    (hΦ : ∀ q K, (Φ q).app K = repointedArrow γ (1 : ℕ) q K)
    (hcells : ∀ q, InjectiveOnCells (Bridge.cellsMap 1 (arrowFibreFst γ G Φ q)) ∧
      FullOnCells (Bridge.cellsMap 1 (arrowFibreFst γ G Φ q)))
    (hgood : ∀ q : Fin 2 → (Q.obj (1 : ℕ)) _⦋0⦌,
      ∃ (p : labelObj P C₀ (vectObj P C₀) ⟶
          C₀.obj (markedEnd γ (1 : ℕ) (q 0)))
        (p' : labelObj P C₀ (vectObj P C₀) ⟶
          C₀.obj (markedEnd γ (1 : ℕ) (q 1)))
        (pointing : ∀ a : (arrowFibre γ G Φ q).Obj, p' ⟶ p ≫ (C₀.hom _ _).obj
          (hoCat.mk (objMap (arrowFibreFst γ G Φ q) a))),
        IsPoint P C₀ R p ∧
          (∀ a b (d : ((arrowFibre γ G Φ q).homSpace a b).Obj),
            IsGood P C₀ R (pointing a) (pointing b)
              (p ◁ (C₀.hom _ _).map
                (hoCat.homMk (objMap (homSpaceMap (arrowFibreFst γ G Φ q) a b) d)))) ∧
          ∀ a b (φ : hoCat.mk (objMap (arrowFibreFst γ G Φ q) a) ⟶
              hoCat.mk (objMap (arrowFibreFst γ G Φ q) b)),
            IsGood P C₀ R (pointing a) (pointing b)
                (p ◁ (C₀.hom _ _).map φ) →
              ∃ d : ((arrowFibre γ G Φ q).homSpace a b).Obj,
                hoCat.homMk (objMap (homSpaceMap (arrowFibreFst γ G Φ q) a b) d) = φ) :
    AdmitsAdjointCells (D.cells 2) := by
  refine admitsAdjointCells_succ_of_maps one_pos fun z => ?_
  let K : (Fin 3 → SimplexCategory)ᵒᵖ := op ((cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌))
  let w := (G.app (op ((consFunctor 3).obj (⦋1⦌, K.unop)))).app (op ⦋0⦌) z
  let q := fun v : Fin 2 => (hoPullback.snd _ _ ≫ vertexPower.π (op ⦋1⦌) (Q.obj (1 : ℕ)) v).app
    (op ⦋0⦌) (show (hoPullback (vertexLegAt A (1 : ℕ) (op ⦋1⦌) K)
      ((vertexPower.obj (op ⦋1⦌)).map (markAt A γ (1 : ℕ) K))) _⦋0⦌ from w)
  obtain ⟨r₀, hr⟩ := exists_repointedArrow_eq γ (1 : ℕ) q K w fun _ => rfl
  obtain ⟨p, p', pointing, hp, hgood, hlift⟩ := hgood q
  have : SSet.KanComplex ((((repointed (n := 2 + 1) A γ).obj (1 : ℕ)).curry (n := 3) _⦋1⦌).obj K) :=
    hB.1.kanComplex_obj 0 _
  obtain ⟨ω, hω⟩ := exists_hoPullback_point_snd ((Φ q).app K)
    (((curryMap G).app (op ⦋1⦌)).app K) (a := r₀) (b := z) (by
      rw [hΦ]
      exact congrArg SSet.π₀.mk hr)
  exact ⟨arrowFibre γ G Φ q, hoPullbackFunctor.snd (Φ q) ((curryMap G).app (op ⦋1⦌)), ω,
    admitsAdjointCells_one_of_pointed_map (arrowFibreFst γ G Φ q) pointing hR hC hp
      (isNFoldSegal_hoPullbackFunctor _ _ (P.complete.1.homSpace _ _) (hB.curry_obj ⦋1⦌)
        (hD.curry_obj ⦋1⦌)) (hcells q).1 (hcells q).2 hgood hlift,
    congrArg SSet.π₀.mk hω⟩

end Repointed

section Part

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {S : SubBrTens k}

/-- **Adjoints of the 2-cells of a part over `RigidBrTens`.** -/
theorem admitsAdjointCells_two_rigidPart (hS : S.IsRigidBrTens)
    (hB : IsSymmetricMonoidal (pointed P hP S))
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (hD : IsSymmetricMonoidal D)
    (F : D ⟶ pointed P hP S)
    (Φ : ∀ q : Fin 2 → ((pointSpace P hP S).obj (1 : ℕ)) _⦋0⦌,
      (A.obj (1 : ℕ)).homSpace (markedEnd (pointSpaceTarget P hP S) (1 : ℕ) (q 0))
          (markedEnd (pointSpaceTarget P hP S) (1 : ℕ) (q 1)) ⟶
        ((pointed P hP S).obj (1 : ℕ)).curry _⦋1⦌)
    (hΦ : ∀ q K, (Φ q).app K = repointedArrow (pointSpaceTarget P hP S) (1 : ℕ) q K)
    (hcells : ∀ q,
      InjectiveOnCells (Bridge.cellsMap 1
          (arrowFibreFst (pointSpaceTarget P hP S) (F.app (1 : ℕ)) Φ q)) ∧
        FullOnCells (Bridge.cellsMap 1
          (arrowFibreFst (pointSpaceTarget P hP S) (F.app (1 : ℕ)) Φ q)))
    (hgood : ∀ q : Fin 2 → ((pointSpace P hP S).obj (1 : ℕ)) _⦋0⦌,
      ∃ (p : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
          markedObj P.complete (markedEnd (pointSpaceTarget P hP S) (1 : ℕ) (q 0)))
        (p' : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
          markedObj P.complete (markedEnd (pointSpaceTarget P hP S) (1 : ℕ) (q 1)))
        (pointing : ∀ a : (arrowFibre (pointSpaceTarget P hP S)
            (F.app (1 : ℕ)) Φ q).Obj,
          p' ⟶ p ≫ (markedHom P.complete _ _).obj (hoCat.mk (objMap (arrowFibreFst
            (pointSpaceTarget P hP S) (F.app (1 : ℕ)) Φ q) a))),
        IsPoint P (markedComparison P.complete) S p ∧
          (∀ a b (d : ((arrowFibre (pointSpaceTarget P hP S)
              (F.app (1 : ℕ)) Φ q).homSpace a b).Obj),
            IsGood P (markedComparison P.complete) S (pointing a) (pointing b)
              (p ◁ (markedHom P.complete _ _).map (hoCat.homMk (objMap (homSpaceMap
                (arrowFibreFst (pointSpaceTarget P hP S)
                  (F.app (1 : ℕ)) Φ q) a b) d)))) ∧
          ∀ a b (φ : hoCat.mk (objMap (arrowFibreFst (pointSpaceTarget P hP S)
              (F.app (1 : ℕ)) Φ q) a) ⟶
              hoCat.mk (objMap (arrowFibreFst (pointSpaceTarget P hP S)
                (F.app (1 : ℕ)) Φ q) b)),
            IsGood P (markedComparison P.complete) S (pointing a) (pointing b)
                (p ◁ (markedHom P.complete _ _).map φ) →
              ∃ d : ((arrowFibre (pointSpaceTarget P hP S)
                  (F.app (1 : ℕ)) Φ q).homSpace a b).Obj,
                hoCat.homMk (objMap (homSpaceMap (arrowFibreFst (pointSpaceTarget P hP S)
                  (F.app (1 : ℕ)) Φ q) a b) d) = φ) :
    AdmitsAdjointCells ((D.obj (1 : ℕ)).cells 2) := by
  have hC₀ : ∀ x y, ((markedComparison P.complete).hom x y).EssSurj :=
    fun x y => essSurj_markedHom P.complete x y
  exact admitsAdjointCells_two_of_repointed (C₀ := markedComparison P.complete)
    (pointSpaceTarget P hP S) (F.app (1 : ℕ)) Φ hS
    (closed_of_isRigidBrTens hC₀ hS) (hB.1 _) (hD.1 _) hΦ
    hcells hgood

end Part

end BraidedDualizability.RigidField

end
