import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.TangleGeneral.Generation.Proofs.Classes.Filtration
import Canon.TangleGeneral.Local.Proofs.Closure
import Canon.TangleGeneral.Local.Proofs.Subdiagram
import Canon.TangleGeneral.Slices.Proofs.Setting

/-!
# Forgetting the marks of curves

The marks of a family of curves are the continuous maps to a vector space, so scaling them gives
a homotopy from the marked families to those with zero marks. Forgetting the marks is therefore a
weak equivalence on every level, over every subdiagram of framed curves. A family of marked
curves has no horizontal point exactly when its height has no critical point, so this gives the
regular curves, and forgetting is local on the framed curves as soon as these are local in all
marked curves.

## Main definitions

* `TangleGeneral.Generation.Marked.zeroMark`: curves with zero marks.
* `TangleGeneral.Generation.Marked.forgetOn S`: forgetting over a subdiagram.

## Main results

* `TangleGeneral.Generation.Marked.isWeakEquivalence_forgetOn`.
* `TangleGeneral.Generation.regularCurves_eq_preimage`.
* `TangleGeneral.Generation.isLocal_framedCurves_forget`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Labels (points)
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ}

namespace MarkedSimplex

/-- The family with its marks scaled by a function of the parameter. -/
def scale (u : C(ExtSimplex l, ℝ)) (σ : MarkedSimplex kk l) : MarkedSimplex kk l where
  toTangSimplex := σ.toTangSimplex
  mark := ⟨fun q ↦ u q.1.2 • σ.mark q,
    (u.continuous.comp (continuous_snd.comp continuous_subtype_val)).smul σ.mark.continuous⟩

/-- A family of curves with zero marks. -/
def ofTang (τ : TangSimplex 0 k 1 kk l) : MarkedSimplex kk l where
  toTangSimplex := τ
  mark := 0

end MarkedSimplex

namespace Marked

/-- Curves with zero marks, a right inverse of forgetting. -/
def zeroMark (k : ℕ) : Tang 0 k 1 ⟶ Marked k where
  app _ :=
    { app := fun _ ↦ TypeCat.ofHom MarkedSimplex.ofTang
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- Forgetting the marks over a subdiagram of the curves. -/
def forgetOn (S : Sub (Tang 0 k 1)) :
    (Sub.preimage (forget k) S).toDiagram ⟶ S.toDiagram :=
  Sub.lift ((Sub.preimage (forget k) S).ι ≫ forget k) S fun z ↦ z.2

/-- Forgetting over a subdiagram followed by the inclusion. -/
theorem forgetOn_ι (S : Sub (Tang 0 k 1)) :
    forgetOn S ≫ S.ι = (Sub.preimage (forget k) S).ι ≫ forget k :=
  rfl

/-- The function on the extended simplex given by a simplex of `Δ[1]`. -/
def param {L : SimplexCategoryᵒᵖ} (θ : (Δ[1] : SSet.{0}).obj L) :
    C(ExtSimplex L.unop.len, ℝ) :=
  ⟨ExtSimplex.affine fun j ↦ (((SSet.stdSimplex.objEquiv θ).toOrderHom j : ℕ) : ℝ),
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩

/-- Scaling the marks, as a homotopy of a level over a subdiagram. -/
def scaleHomotopy (S : Sub (Tang 0 k 1)) (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    (Sub.preimage (forget k) S).toDiagram.obj K ⊗ (Δ[1] : SSet.{0}) ⟶
      (Sub.preimage (forget k) S).toDiagram.obj K where
  app L := TypeCat.ofHom fun p ↦ ⟨MarkedSimplex.scale (param p.2) p.1.1, p.1.2⟩
  naturality L L' f := by
    ext p : 3
    refine Subtype.ext (MarkedSimplex.ext_mark rfl fun q _ _ ↦ ?_)
    exact congrArg₂ (fun (a : ℝ) (v : Fin (k + 1) → ℝ) ↦ a • v)
      (ExtSimplex.affine_map f.unop.toOrderHom
        (fun j ↦ (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) q.2).symm rfl

/-- Forgetting the marks is a weak equivalence on each level over every subdiagram. -/
theorem isWeakEquivalence_forgetOn (S : Sub (Tang 0 k 1))
    (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((forgetOn S).app K) := by
  let P := Sub.preimage (forget k) S
  let g : S.toDiagram ⟶ P.toDiagram := Sub.lift (S.ι ≫ zeroMark k) P fun z ↦ z.2
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (g.app K) ?_
    (congrArg HigherCat.HomotopyClass.mk (rfl : g.app K ≫ (forgetOn S).app K = 𝟙 _))
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy
    (⟨{ h := scaleHomotopy S K
        h₀ := ?_
        h₁ := ?_
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }⟩ : Nonempty (SSet.Homotopy _ _)).some
  · ext L z
    refine Subtype.ext (MarkedSimplex.ext_mark rfl fun q _ _ ↦ ?_)
    change ExtSimplex.affine (fun _ ↦ ((0 : ℕ) : ℝ)) q.2 • _ = (0 : Fin (k + 1) → ℝ)
    simp only [Nat.cast_zero, ExtSimplex.affine_zero, zero_smul]
  · ext L z
    refine Subtype.ext (MarkedSimplex.ext_mark rfl fun q _ _ ↦ ?_)
    change ExtSimplex.affine (fun _ ↦ ((1 : ℕ) : ℝ)) q.2 • (_ : Fin (k + 1) → ℝ) = _
    simp only [Nat.cast_one, ExtSimplex.affine_one, one_smul]
    rfl

/-- Forgetting the marks over a subdiagram is local. -/
theorem isLocal_forgetOn (S : Sub (Tang 0 k 1)) : IsLocal (forgetOn S) :=
  Local.isLocal_of_levelwise fun K ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_forgetOn S K)

/-- Forgetting all marks is local. -/
theorem isLocal_forget (k : ℕ) : IsLocal (forget k) := by
  have h := (isLocal_forgetOn (Sub.full (Tang 0 k 1))).comp
    (have := Sub.isIso_ι_full (Tang 0 k 1); Local.isLocal_of_isIso (Sub.full (Tang 0 k 1)).ι)
  rw [forgetOn_ι] at h
  exact IsLocal.of_comp_left
    (have := Sub.isIso_ι_full (Marked k); Local.isLocal_of_isIso (Sub.full (Marked k)).ι) h

end Marked

/-- The height has no critical point exactly when no point is horizontal. -/
theorem isRegular_iff_forall_not_isHorizontal (σ : PBordSimplex 0 1 (k + 1) kk l) :
    Slices.IsRegular (n := 0) σ ↔ ∀ x ∈ σ.M, ¬ IsHorizontal σ.M x := by
  refine forall₂_congr fun x hx ↦ ?_
  have hx' : x.toAmbient ∈ Total.toAmbient '' σ.M := ⟨x, hx, rfl⟩
  obtain ⟨hF, hsub⟩ := (isSubmersiveOnAt_iff_map_tangentSpace hx').1 (σ.submersion x hx)
  rw [isSubmersiveOnAt_iff_map_tangentSpace hx']
  constructor
  · rintro ⟨-, hmap⟩ hh
    obtain ⟨e, he, hew⟩ := hmap.ge (show ((fun _ ↦ 1, 0) : _ × (Fin (l + 1) → ℝ)) ∈
      Submodule.prod ⊤ (simplexDirection l) from ⟨trivial, zero_mem _⟩)
    have h2 : e.2.2 = 0 := congrArg Prod.snd hew
    have h1 : e.2.1 (Fin.last k) = 1 :=
      congrFun (congrArg Prod.fst hew) ⟨Fin.last k, le_rfl⟩
    have hv : (e.1, e.2.1) ∈ verticalSpace σ.M x := by
      change ((e.1, e.2.1, 0) : Ambient 0 (k + 1) l) ∈ tangentSpace _ _
      rw [← h2]
      exact he
    exact one_ne_zero (h1.symm.trans (hh _ hv))
  · intro hh
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ verticalSpace σ.M x, u.2 (Fin.last k) ≠ 0 := by
      simpa [IsHorizontal] using hh
    refine ⟨hF, le_antisymm ?_ fun w hw ↦ ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact ⟨trivial, hsub.le ⟨e, he, rfl⟩⟩
    · obtain ⟨e, he, hew⟩ := hsub.ge hw.2
      refine ⟨e + ((w.1 ⟨Fin.last k, le_rfl⟩ - e.2.1 (Fin.last k)) / u.2 (Fin.last k)) •
        ((u.1, u.2, 0) : Ambient 0 (k + 1) l), Submodule.add_mem _ he (Submodule.smul_mem _ _ hu),
        Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) ?_⟩
      · obtain rfl : j = Fin.last k := le_antisymm (Fin.le_last j) hj
        change e.2.1 _ + _ / _ * u.2 _ = _
        rw [div_mul_cancel₀ _ hu0]
        ring
      · change e.2.2 + _ • 0 = w.2
        rw [smul_zero, add_zero]
        exact hew

/-- The regular marked curves are those over the curves without critical points of the height. -/
theorem regularCurves_eq_preimage (k : ℕ) :
    regularCurves k = Sub.preimage (Marked.forget k) (Slices.regularSub 0 k 0) :=
  Sub.ext fun _ ↦ (isRegular_iff_forall_not_isHorizontal _).symm

/-- Forgetting is local on the framed curves when these are local in all marked curves. -/
theorem isLocal_framedCurves_forget (h : IsLocal (framedCurves k).ι) :
    IsLocal ((framedCurves k).ι ≫ Marked.forget k) :=
  h.comp (Marked.isLocal_forget k)

end TangleGeneral.Generation
