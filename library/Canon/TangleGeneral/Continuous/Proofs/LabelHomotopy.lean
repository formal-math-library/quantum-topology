import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.TangleGeneral.Continuous.Proofs.Model
import Canon.TangleGeneral.Labels.Proofs.MemberPoint

/-!
# Moving the labels of continuous families

A map over the planes moves the labels of continuous families of tangles, and one depending on a
parameter moves them along any function of the parameters of a family.  So a homotopy equivalence
of label spaces over the planes gives weak equivalences of the continuous models.

## Main definitions

* `TangleGeneral.Continuous.contMapPoint`: the map of continuous models.
* `TangleGeneral.Continuous.contPointHomotopy`: the homotopy of a homotopy of labels.

## Main results

* `TangleGeneral.Continuous.isWeakEquivalence_contMapPoint`: a retraction with a homotopy over
  the planes to the identity gives a weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord
open TangleGeneral.Labels (PathSpace pathMap mapPoint isTangFamily_mapPoint)
open Canon.Bordism (edgeParam edgeParam_map edgeParam_ι₀ edgeParam_ι₁)
open CobordismLow (totalSet)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {K : Fin (k + n) → ℕ} {P : Type} [TopologicalSpace P] {T X Y : Type}
  [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y] {π : C(X, Plane k n)}
  {π' : C(Y, Plane k n)}

/-- Moving the labels by a map which follows a function of the parameters keeps families. -/
theorem IsTangFamily.mapPoint_param (c : C(T × X, Y)) (hc : ∀ u x, π' (c (u, x)) = π x)
    (θ : C(P, T)) {v : P → TangMember π K} (hv : IsTangFamily v) :
    IsTangFamily fun s ↦ mapPoint (c.curry (θ s)) (hc (θ s)) (v s) := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  refine ⟨hv.isMemberFamily, hv.fst_eq_zero,
    fun s e he ↦ congrArg (Option.map _) (hv.label_eq_none s e he),
    ⟨fun p ↦ pathMap (c.curry (θ p.1.2)) (hc (θ p.1.2)) (w p), ?_,
      fun p ↦ ⟨congrArg (Option.map _) (hwv p).1, (hwv p).2⟩⟩⟩
  exact ((c.continuous.comp ((θ.continuous.comp (continuous_snd.comp
    continuous_subtype_val)).prodMk (continuous_fst.comp (continuous_subtype_val.comp hw)))).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp hw))).subtype_mk _

/-- Moving the labels of continuous families by a map over the planes. -/
def contMapPoint (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) (K : Fin (k + n) → ℕ) :
    (tangModel π K).cont ⟶ (tangModel π' K).cont where
  app _ := TypeCat.ofHom fun v ↦ ⟨fun s ↦ mapPoint f hf (v.1 s), isTangFamily_mapPoint f hf v.2⟩
  naturality _ _ _ := rfl

/-- Moving the labels along a homotopy, on continuous families. -/
def contPointHomotopy (c : C(I × X, X)) (hc : ∀ u x, π (c (u, x)) = π x) (K : Fin (k + n) → ℕ) :
    (tangModel π K).cont ⊗ (Δ[1] : SSet.{0}) ⟶ (tangModel π K).cont where
  app _ := TypeCat.ofHom fun z ↦
    ⟨fun s ↦ mapPoint (c.curry (edgeParam z.2 s)) (hc (edgeParam z.2 s)) (z.1.1 s),
      IsTangFamily.mapPoint_param c hc (edgeParam z.2) z.1.2⟩
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| funext fun s ↦ by
    have h : edgeParam (((Δ[1] : SSet.{0}).map f) z.2) s =
        edgeParam z.2 (Canon.TopologicalSimplex.map f.unop s) :=
      congrFun (congrArg DFunLike.coe (edgeParam_map f z.2)) s
    change mapPoint (c.curry (edgeParam (((Δ[1] : SSet.{0}).map f) z.2) s)) _ _ = _
    simp only [h]
    rfl

/-- **A homotopy equivalence of labels over the planes**: a map with a right inverse over the
planes and a homotopy over the planes from the composite to the identity moves the labels of
continuous families by a weak equivalence. -/
theorem isWeakEquivalence_contMapPoint (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) (g : C(Y, X))
    (hg : ∀ y, π (g y) = π' y) (hfg : ∀ y, f (g y) = y) (c : C(I × X, X))
    (hc : ∀ u x, π (c (u, x)) = π x) (hc₀ : ∀ x, c (0, x) = g (f x)) (hc₁ : ∀ x, c (1, x) = x)
    (K : Fin (k + n) → ℕ) : Canon.IsWeakEquivalence (contMapPoint f hf K) := by
  have hmap : ∀ {A B : C(X, X)} (hA : ∀ x, π (A x) = π x) (hB : ∀ x, π (B x) = π x),
      (∀ x, A x = B x) → ∀ μ : TangMember π K, mapPoint A hA μ = mapPoint B hB μ :=
    fun hA hB h μ ↦ by
      obtain rfl := ContinuousMap.ext h
      rfl
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (HigherCat.isWeakEquivalence_of_homotopyInverse _ (contMapPoint g hg K) ?_ ?_)
  · refine HigherCat.HomotopyClass.mk_eq_of_homotopy
      (⟨{ h := contPointHomotopy c hc K
          h₀ := ?_
          h₁ := ?_
          rel := by
            ext _ ⟨⟨_, hx⟩, _⟩
            simp at hx }⟩ : Nonempty (SSet.Homotopy _ _)).some
    · ext L z
      refine Subtype.ext (funext fun s ↦ ?_)
      change mapPoint _ _ (z.1 s) = mapPoint g hg (mapPoint f hf (z.1 s))
      refine (hmap (B := g.comp f) _ (fun x ↦ (hg _).trans (hf x)) (fun x ↦ ?_) _).trans ?_
      · exact (congrArg (fun u ↦ c (u, x)) (Subtype.ext (edgeParam_ι₀ z s))).trans (hc₀ x)
      · refine TangMember.ext rfl (funext fun e ↦ ?_)
        change _ = (((z.1 s).label e).map (pathMap f hf)).map (pathMap g hg)
        rw [Option.map_map]
        rfl
    · ext L z
      refine Subtype.ext (funext fun s ↦ ?_)
      change mapPoint _ _ (z.1 s) = z.1 s
      refine (hmap (B := .id X) _ (fun _ ↦ rfl) (fun x ↦ ?_) _).trans ?_
      · exact (congrArg (fun u ↦ c (u, x)) (Subtype.ext (edgeParam_ι₁ z s))).trans (hc₁ x)
      · exact TangMember.ext rfl (funext fun e ↦ Option.map_id')
  · refine congrArg HigherCat.HomotopyClass.mk ?_
    ext L z
    refine Subtype.ext (funext fun s ↦ TangMember.ext rfl (funext fun e ↦ ?_))
    change ((((z.1 s).label e).map (pathMap g hg)).map (pathMap f hf)) = _
    rw [Option.map_map]
    refine (congrArg (fun a ↦ ((z.1 s).label e).map a) (funext fun w ↦ ?_)).trans Option.map_id'
    exact Subtype.ext (Prod.ext (hfg _) rfl)

end TangleGeneral.Continuous
