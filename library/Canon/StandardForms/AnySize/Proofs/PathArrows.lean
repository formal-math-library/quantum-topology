import Canon.Lemmas.HigherCat.PathArrow
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.UniverseSegal
import Canon.StandardForms.AnySize.Noncompact

/-!
# Invertible arrows along paths of objects

The invertible arrow along a path of objects of a Segal space is natural, also along families of
maps between two universes.  The path that a vertex of a space of homotopy coherent maps has on an
arrow of the indices is its value on the chain of this arrow.

## Main results

* `StandardForms.AnySize.map_pathHoArrow`: images of arrows along paths.
* `StandardForms.AnySize.hoMap_pathHoArrow`: their images along families between two universes.
* `StandardForms.AnySize.pathMap_evalEdge`: the paths of homotopy coherent maps.
-/

universe w a b

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherCat
open CobordismProgram (evalEdge)

noncomputable section

namespace StandardForms.AnySize

section Paths

variable {S S' : SimplicialObject SSet.{w}}

/-- The arrow of a path, with names for the ends of the path. -/
theorem pathHoArrow_eq (γ : Δ[1] ⟶ S _⦋0⦌) {x y : (S _⦋0⦌) _⦋0⦌}
    (hx : intervalVertex 0 ≫ γ = SSet.const x) (hy : intervalVertex 1 ≫ γ = SSet.const y) :
    pathHoArrow S γ = ⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint S
      ((S.σ 0).app (op ⦋0⦌) x) (SSet.const x) γ
      ((SSet.comp_const _ _).trans (congrArg SSet.const (mapSpace.edgeSource_σ S x).symm))
      (SSet.comp_const _ _)
      (hx.trans (congrArg SSet.const (mapSpace.edgeTarget_σ S x).symm)) hy))⟩ := by
  obtain rfl : x = SSet.yonedaEquiv (intervalVertex 0 ≫ γ) := by rw [hx, SSet.yonedaEquiv_const]
  obtain rfl : y = SSet.yonedaEquiv (intervalVertex 1 ≫ γ) := by rw [hy, SSet.yonedaEquiv_const]
  rfl

/-- A map takes the arrow of a path to the arrow of the image path. -/
theorem map_pathHoArrow (φ : S ⟶ S') (γ : Δ[1] ⟶ S _⦋0⦌) :
    (pathHoArrow S γ).map φ = pathHoArrow S' (γ ≫ φ.app (op ⦋0⦌)) := by
  have h : ∀ i : Fin 2, intervalVertex i ≫ γ ≫ φ.app (op ⦋0⦌) = SSet.const
      ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex i ≫ γ))) := fun i => by
    rw [← Category.assoc, ← SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _) |>.symm
  rw [pathHoArrow_eq _ (h 0) (h 1)]
  refine congrArg (fun c : SSet.π₀ (mapSpace S' _ _) => (⟨_, _, c⟩ : HoArrow S')) ?_
  refine (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.mk_congr _ _ ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
      (Category.comp_id _) ?_)
  · exact NatTrans.congr_app (φ.naturality (SimplexCategory.σ 0).op) (op ⦋0⦌) |>
      fun e => ConcreteCategory.congr_hom e _
  · rw [pathSpace.ofHom_map]
    refine congrArg pathSpace.ofHom (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [SSet.const_comp]
    · simp

end Paths

section Edges

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{w}}

/-- The path on an arrow, as a map: the value of the family on the chain of the arrow. -/
theorem pathMap_evalEdge {d d' : D} (α : d ⟶ d') (x : F.obj d _⦋0⦌) (Z : (coherentNat F G) _⦋0⦌) :
    pathMap ((evalEdge (G := G) α x).app _ Z) =
      lift (SSet.const x) (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _)) ≫
        Z.1 1 (ComposableArrows.mk₁ α) := by
  obtain ⟨R, rfl⟩ := SSet.yonedaEquiv.surjective Z
  rw [← SSet.yonedaEquiv_comp, pathMap, Equiv.symm_apply_apply, MonoidalClosed.uncurry_natural_left,
    evalEdge, MonoidalClosed.uncurry_curry]
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_
  let p := (SSet.stdSimplex.isTerminalObj₀.from Δ[1]).app m s
  have hR : R.app m p = (coherentNat F G).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      (SSet.yonedaEquiv R) := by
    refine Eq.trans (congrArg (R.app m) ?_) (NatTrans.naturality_apply R _ _)
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  show ((R.app m p).1 1 (ComposableArrows.mk₁ α)).app m _ = _
  rw [hR]
  refine congrArg (((SSet.yonedaEquiv R).1 1 (ComposableArrows.mk₁ α)).app m)
    (Prod.ext rfl (Prod.ext rfl ?_))
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- Maps of the values carry paths on arrows to paths on arrows. -/
theorem pathMap_evalEdge_comp {G' : D ⥤ SSet.{w}} (β : G ⟶ G') {d d' : D} (α : d ⟶ d')
    (x : F.obj d _⦋0⦌) (Z : (coherentNat F G) _⦋0⦌) :
    pathMap ((evalEdge (G := G) α x).app _ Z) ≫ β.app d' =
      pathMap ((evalEdge (G := G') α x).app _ ((coherentNat.postcomp F β).app _ Z)) := by
  rw [pathMap_evalEdge, pathMap_evalEdge]
  rfl

end Edges

section Families

open BraidedDualizability.BrTensModel.Small BraidedDualizability.FFTEngine

variable {Z : SSet.{a}} {Z' : SSet.{b}} {S : UHom Z Z'}

/-- A family which takes one path to another commutes with the points of the path spaces. -/
theorem commutes_ofHom {γ : Δ[1] ⟶ Z} {γ' : Δ[1] ⟶ Z'} (h : (UHom.simplex ⦋1⦌).Commutes S γ γ') :
    (UHom.simplex ⦋0⦌).Commutes S.paths (pathSpace.ofHom γ) (pathSpace.ofHom γ') := by
  intro m x
  obtain ⟨m⟩ := m
  obtain ⟨φ, rfl⟩ := SSet.yonedaEquiv.surjective x
  rw [← SSet.yonedaEquiv_comp, UHom.paths_app_yonedaEquiv, ← UHom.yonedaEquiv_conj,
    ← SSet.yonedaEquiv_comp]
  congr 1
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_natural_left, pathSpace.ofHom,
    pathSpace.ofHom, uncurry_curry, uncurry_curry]
  refine SSet.hom_ext fun m' => ConcreteCategory.hom_ext _ _ fun y => ?_
  exact h _ _

variable {X : SimplicialObject SSet.{a}} {Y : SimplicialObject SSet.{b}} (T : UTrans X Y)

/-- Families take the arrow along a path to the arrow along its image. -/
theorem hoMap_pathHoArrow {γ : Δ[1] ⟶ X _⦋0⦌} {γ' : Δ[1] ⟶ Y _⦋0⦌}
    (h : (UHom.simplex ⦋1⦌).Commutes (T.app (op ⦋0⦌)) γ γ') :
    hoMap T (pathHoArrow X γ) = pathHoArrow Y γ' := by
  have hi : ∀ i : Fin 2, (UHom.simplex ⦋0⦌).Commutes (T.app (op ⦋0⦌)) (intervalVertex i ≫ γ)
      (intervalVertex i ≫ γ') := fun i => UHom.Commutes.comp (T := UHom.simplex ⦋1⦌)
        (fun _ _ => rfl) h
  have hp : ∀ i : Fin 2, pt T (SSet.yonedaEquiv (intervalVertex i ≫ γ)) =
      SSet.yonedaEquiv (intervalVertex i ≫ γ') := fun i => UHom.app_yonedaEquiv (hi i)
  rw [pathHoArrow, hoMap_eq T (hp 0) (hp 1)]
  refine congrArg (fun q => (⟨_, _, SSet.π₀.mk q⟩ : HoArrow Y)) (UHom.app_yonedaEquiv ?_)
  refine UHom.commutes_fibreProduct _ _ ?_ ?_ ?_
  · rw [mapSpace.pathPoint, mapSpace.pathPoint, hoPullback.mk_fst, hoPullback.mk_fst]
    have h : (T.app (op ⦋1⦌)).app (op ⦋0⦌)
        ((X.σ 0).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 0 ≫ γ))) =
        (Y.σ 0).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 0 ≫ γ')) :=
      (T.natural _ _ _).trans (congrArg _ (hp 0))
    exact h ▸ commutes_constPoint _ _
  · rw [mapSpace.pathPoint, mapSpace.pathPoint, hoPullback.mk_snd, hoPullback.mk_snd]
    exact UHom.Commutes.id _
  · rw [mapSpace.pathPoint, mapSpace.pathPoint, hoPullback.mk_path, hoPullback.mk_path]
    refine commutes_ofHom fun m x => Prod.ext ?_ (h m x)
    exact ((T.app _).naturality _ _).trans (congrArg _ (hp 0))

/-- Families which take the value of one coherent vertex on an arrow to that of another carry the
paths on the arrow to each other. -/
theorem commutes_evalEdge {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{a}} {F' G' : D ⥤ SSet.{b}}
    {d d' : D} {S : UHom (G.obj d') (G'.obj d')} (α : d ⟶ d') (x : F.obj d _⦋0⦌)
    (x' : F'.obj d _⦋0⦌) (Z : (coherentNat F G) _⦋0⦌) (Z' : (coherentNat F' G') _⦋0⦌)
    (h : (UHom.simplex ⦋1⦌).Commutes S
      (lift (SSet.const x) (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _)) ≫
        Z.1 1 (ComposableArrows.mk₁ α))
      (lift (SSet.const x') (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _)) ≫
        Z'.1 1 (ComposableArrows.mk₁ α))) :
    (UHom.simplex ⦋1⦌).Commutes S (pathMap ((evalEdge (G := G) α x).app _ Z))
      (pathMap ((evalEdge (G := G') α x').app _ Z')) := by
  rw [pathMap_evalEdge, pathMap_evalEdge]
  exact h

end Families

end StandardForms.AnySize
