import Canon.CobordismGeneral.Values.Proofs.Exchange.FibreComplete
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# The ends of the levels of an injectively fibrant diagram

Two maps of indices which never give one map give a monomorphism out of two corepresented
diagrams.  So in an injectively fibrant diagram the pair of maps of levels is a fibration: in
particular the ends of the edges in the second last of any number of directions.

## Main results

* `TangleGeneral.Values.fibration_lift_map`: pairs of maps of levels.
* `TangleGeneral.Values.fibration_squareColumns_tripleCells`: the ends of edges of the last two of
  three directions.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart (squareColumns)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ}

/-- Maps out of two diagrams side by side are pairs of maps. -/
theorem isIso_lift_precomp_sigmaι (X : Fin 2 → Local.Diagram N) (Z : Local.Diagram N) :
    IsIso (lift (Canon.mapSpace.precomp (Local.sigmaι (X := X) 0) Z)
      (Canon.mapSpace.precomp (Local.sigmaι (X := X) 1) Z)) := by
  let P := Canon.mapSpace (X 0) Z ⊗ Canon.mapSpace (X 1) Z
  let π : ∀ i, P ⟶ Canon.mapSpace (X i) Z := fun i ↦ match i with
    | 0 => fst _ _
    | 1 => snd _ _
  let glue := (Canon.mapSpace.cotensorEquiv P).symm
    (Local.sigmaDesc fun i ↦ Canon.mapSpace.cotensorEquiv P (π i))
  have hglue : ∀ i, glue ≫ Canon.mapSpace.precomp (Local.sigmaι (X := X) i) Z = π i :=
    fun i ↦ (Canon.mapSpace.cotensorEquiv P).injective (by
      rw [Canon.mapSpace.cotensorEquiv_precomp, Equiv.apply_symm_apply]
      rfl)
  refine ⟨glue, ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · refine (Canon.mapSpace.cotensorEquiv _).injective (Local.sigma_hom_ext fun i ↦ ?_)
    rw [← Canon.mapSpace.cotensorEquiv_precomp, ← Canon.mapSpace.cotensorEquiv_precomp,
      Category.assoc, hglue, Category.id_comp]
    fin_cases i
    · exact congrArg _ (lift_fst _ _)
    · exact congrArg _ (lift_snd _ _)
  · rw [Category.assoc, lift_fst, Category.id_comp]
    exact hglue 0
  · rw [Category.assoc, lift_snd, Category.id_comp]
    exact hglue 1

/-- **Pairs of maps of levels.** When two maps out of an index never give one map, the pair of the
maps of levels of an injectively fibrant diagram is a fibration. -/
theorem fibration_lift_map {Z : Local.Diagram N} (hZ : Canon.IsInjectivelyFibrant Z)
    {a b : (Fin N → SimplexCategory)ᵒᵖ} (f : Fin 2 → (a ⟶ b))
    (hf : ∀ (v v' : Fin 2) {J : (Fin N → SimplexCategory)ᵒᵖ} (g g' : b ⟶ J),
      f v ≫ g = f v' ≫ g' → v = v' ∧ g = g') :
    Fibration (lift (Z.map (f 0)) (Z.map (f 1))) := by
  let s : Local.sigmaDiagram (fun _ : Fin 2 ↦ Canon.mapSpace.corep b) ⟶ Canon.mapSpace.corep a :=
    Local.sigmaDesc fun v ↦ Canon.mapSpace.corepMap (f v)
  have : Mono s := (NatTrans.mono_iff_mono_app _).2 fun d ↦
    (NatTrans.mono_iff_mono_app _).2 fun l ↦ (mono_iff_injective _).2 (by
      rintro ⟨v, g⟩ ⟨v', g'⟩ e
      obtain ⟨rfl, rfl⟩ := hf v v' g g' e
      rfl)
  have := Canon.mapSpace.fibration_precomp s hZ
  have := isIso_lift_precomp_sigmaι (fun _ : Fin 2 ↦ Canon.mapSpace.corep b) Z
  let e := Canon.mapSpace.evalCorep b Z
  have : IsIso (e.hom ⊗ₘ e.hom) :=
    ⟨e.inv ⊗ₘ e.inv, by ext : 1 <;> simp, by ext : 1 <;> simp⟩
  have h : lift (Z.map (f 0)) (Z.map (f 1)) = (Canon.mapSpace.evalCorep a Z).inv ≫
      Canon.mapSpace.precomp s Z ≫
      lift (Canon.mapSpace.precomp (Local.sigmaι (0 : Fin 2)) Z)
        (Canon.mapSpace.precomp (Local.sigmaι (1 : Fin 2)) Z) ≫ (e.hom ⊗ₘ e.hom) := by
    have key : ∀ v, Canon.mapSpace.precomp s Z ≫ Canon.mapSpace.precomp (Local.sigmaι v) Z ≫ e.hom =
        (Canon.mapSpace.evalCorep a Z).hom ≫ Z.map (f v) := fun v ↦ by
      rw [← Category.assoc, ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_corepMap]
      rfl
    rw [Iso.eq_inv_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc, key]
    · simp only [Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc, key]
  rw [h]
  infer_instance

/-- **The ends of the edges** of the last two of three directions, over any simplex of the first,
form a fibration, the diagram being injectively fibrant. -/
theorem fibration_squareColumns_tripleCells {V : Local.Diagram 3}
    (hV : Canon.IsInjectivelyFibrant V) (q : SimplexCategoryᵒᵖ) :
    Fibration (squareColumns ((CobordismGeneral.Exchange.tripleCells V).obj q) (op ⦋0⦌)) := by
  let G := cellIndexFunctor 2 3 ⋙ Prod.sectR q.unop _ ⋙
    CobordismGeneral.DualPart.replaceFunctor 0 3
  let c (v : Fin 2) : ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌) :=
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 ⦋0⦌)
  refine fibration_lift_map hV (fun v ↦ (G.map (c v)).op) fun v v' J g g' e ↦ ?_
  have e' := fun m ↦ congrFun (congrArg Quiver.Hom.unop e) m
  have h1 : g.unop (1 : Fin 3) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v =
      g'.unop (1 : Fin 3) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v' := e' 1
  have hv : v = v' := congrArg (fun θ : J.unop 1 ⟶ ⦋1⦌ ↦ θ.toOrderHom 0) h1
  subst hv
  refine ⟨rfl, Quiver.Hom.unop_inj (funext fun m ↦ ?_)⟩
  fin_cases m
  · have h0 : g.unop (0 : Fin 3) ≫ 𝟙 q.unop = g'.unop (0 : Fin 3) ≫ 𝟙 q.unop := e' 0
    exact (cancel_mono (𝟙 q.unop)).1 h0
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

end TangleGeneral.Values

end
