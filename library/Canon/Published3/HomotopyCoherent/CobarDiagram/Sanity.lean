import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.Links2.CobarResolution
import Canon.Lemmas.Links3.HomotopyCoherent.CobarVertex
import Canon.Published3.HomotopyCoherent.CobarDiagram

/-!
# Tests of the cobar construction

* natural transformations into `C(D, D, G)` are the homotopy coherent natural transformations into
  `G`, and this determines `C(D, D, G)`;
* the coaugmentation is a levelwise weak homotopy equivalence, and the values are Kan complexes if
  those of the diagram are;
* over the ordered set `{0 < 1}` the coaugmentation of a constant diagram is not surjective, but on
  the category with a single arrow it is an isomorphism.
-/

namespace Published3.cobarDiagram

universe u

open CategoryTheory Simplicial Opposite HigherCat
open Published2.CobarResolution (hom_ext isCoherent_iff map_val val)

variable {D : Type} [SmallCategory D]

/-- Property. There is a homotopy coherent natural transformation `ε` from `C(D, D, G)` to `G` such
that every homotopy coherent natural transformation from a diagram `F` to `G` is the composite of
exactly one natural transformation from `F` to `C(D, D, G)` with `ε`. -/
theorem exists_universal (G : D ⥤ SSet.{u}) :
    ∃ ε : coherentNat ((cobarDiagram D).obj G) G _⦋0⦌, ∀ (F : D ⥤ SSet.{u})
      (Z : coherentNat F G _⦋0⦌), ∃! ψ : F ⟶ (cobarDiagram D).obj G,
        (coherentNat.precomp ψ G).app _ ε = Z := by
  have h (F : D ⥤ SSet.{u}) (Z : coherentNat F G _⦋0⦌) :
      ∃! ψ : F ⟶ cobar G, (coherentNat.precomp ψ G).app _ (cobar.evaluation G) = Z := by
    refine ⟨cobar.transpose Z, ?_, fun ψ hψ => ?_⟩
    · refine Subtype.ext (funext fun n => funext fun σ => ?_)
      ext m ⟨x, t, κ⟩
      change (Z.1 n σ).app m ((F.map (𝟙 σ.left)).app m ((SSet.yonedaEquiv.symm x).app m
        (SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))), t, _) = (Z.1 n σ).app m (x, t, κ)
      refine congrArg ((Z.1 n σ).app m) (Prod.ext ?_ (Prod.ext rfl ?_))
      · refine (congrArg (fun f : F.obj σ.left ⟶ F.obj σ.left => f.app m _) (F.map_id _)).trans ?_
        exact (SSet.yonedaEquiv_symm_app_objEquiv_symm x _).trans (Functor.map_id_apply _ _ _)
      · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    · have h := cobar.transpose_precomp ψ (cobar.evaluation G)
      rw [cobar.transpose_evaluation, Category.comp_id] at h
      exact h.symm.trans (congrArg cobar.transpose hψ)
  exact ⟨cobar.evaluation G, h⟩

/-- Property. The coaugmentation is a weak homotopy equivalence at every object. -/
theorem isWeakEquivalence_unit (G : D ⥤ SSet.{u}) (d : D) :
    IsWeakEquivalence (((cobarDiagram.unit D).app G).app d) :=
  cobar.isWeakEquivalence_unit_app G d

/-- Property. For a diagram of Kan complexes the values are Kan complexes. -/
theorem kanComplex_obj {G : D ⥤ SSet.{u}} (hG : ∀ d, SSet.KanComplex (G.obj d)) (d : D) :
    SSet.KanComplex (((cobarDiagram D).obj G).obj d) :=
  coherentNat.kanComplex_of_kanComplex hG

/-- Non-example. For the constant diagram of the interval over the ordered set `{0 < 1}`, the value
at `0` has a vertex that does not come from the diagram: it has the value `0` at `0` and the value
`1` at `1`. -/
theorem exists_ne_unit :
    ∃ φ : (((cobarDiagram (Fin 2)).obj ((Functor.const _).obj (Δ[1] : SSet.{0}))).obj 0) _⦋0⦌,
      ∀ x, (((cobarDiagram.unit (Fin 2)).app _).app 0).app _ x ≠ φ := by
  let G : Fin 2 ⥤ SSet.{0} := (Functor.const _).obj Δ[1]
  have hχ (e e' : Fin 2) (_ : (0 : Fin 2) ⟶ e) (q : e ⟶ e') : e ≤ e' := leOfHom q
  refine ⟨(cobar.cutPath (fun e _ => e) hχ (G := G) (𝟙 _)).app (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm 0), fun x hx => ?_⟩
  have h := CobarVertex.map_eq_map_of_unit_eq_cutPath (G := G) (homOfLE zero_le_one) (𝟙 _) _ hχ
    rfl rfl x hx
  exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective h) (by decide)

/-- Example. On the category with a single arrow the coaugmentation is an isomorphism, so the cobar
construction does not change the diagram. -/
theorem isIso_unit (G : Discrete PUnit.{1} ⥤ SSet.{u}) : IsIso ((cobarDiagram.unit _).app G) := by
  have hiso (d : Discrete PUnit.{1}) : IsIso (cobar.eval G d) := by
    have : IsSplitEpi (cobar.eval G d) := ⟨⟨⟨_, cobar.unit_eval G d⟩⟩⟩
    have mono (Δ) : Mono ((cobar.eval G d).app Δ) := by
      rw [mono_iff_injective]
      intro φ ψ h
      refine Subtype.ext (funext fun n => funext fun σ => hom_ext fun f s t => ?_)
      obtain rfl : σ = (nerve _).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
          (ComposableArrows.mk₀ d) :=
        Functor.punit_ext' _ _
      have key (φ : ((cobar G).obj d).obj Δ) : val (φ.1 n _) f s t =
          (G.obj d).map (SSet.stdSimplex.objEquiv t).op ((cobar.eval G d).app Δ φ) := by
        have h := isCoherent_iff.mp φ.2 n 0 (SimplexCategory.const _ _ 0) (ComposableArrows.mk₀ d)
          (ULift.up (𝟙 d)) s t
        change (G.map (𝟙 d)).app _ _ = _ at h
        rw [G.map_id] at h
        refine h.trans ?_
        change _ = (G.obj d).map _ (val (φ.1 0 (ComposableArrows.mk₀ d)) (ULift.up (𝟙 d))
          ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)).app Δ
            (SSet.stdSimplex.objEquiv.symm (𝟙 _))) (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
        refine Eq.trans ?_ (map_val _ _ _ _ _).symm
        congr 1
        exact ((congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id _)).trans
          (Equiv.symm_apply_apply _ t)).symm
      exact (key φ).trans ((congrArg _ h).trans (key ψ).symm)
    have : Mono (cobar.eval G d) := NatTrans.mono_of_mono_app _
    exact isIso_of_mono_of_isSplitEpi _
  have (d : Discrete PUnit.{1}) : IsIso (((cobarDiagram.unit _).app G).app d) := by
    have := hiso d
    have h : (cobar.unit G).app d = inv (cobar.eval G d) :=
      IsIso.eq_inv_of_inv_hom_id (cobar.unit_eval G d)
    exact (h ▸ inferInstance : IsIso ((cobar.unit G).app d))
  exact NatIso.isIso_of_isIso_app _

end Published3.cobarDiagram
