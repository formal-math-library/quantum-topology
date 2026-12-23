/-
Coverings of simplicial sets.
-/
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.SegalComposition
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Coverings of simplicial sets

A map of simplicial sets is a covering when its naturality square at every simplicial operator
is cartesian: a simplex above is determined by the simplex below and any of its faces above.
Coverings are Kan fibrations, a map of coverings that is bijective on the fibres over vertices
is a pullback square, and binary and indexed products of coverings are coverings.

## Main definitions and results

* `BraidedDualizability.FramedPart.IsCovering p`, `IsCovering.fibration`.
* `IsCovering.isPullback`: squares bijective over vertices are pullbacks.
* `isWeakEquivalence_of_isPullback`: base change of weak equivalences of Kan complexes.
-/

universe u

open CategoryTheory Opposite Simplicial HomotopicalAlgebra HigherCat Limits MonoidalCategory
  CartesianMonoidalCategory

open scoped SSet.modelCategoryQuillen

namespace BraidedDualizability.FramedPart

variable {M Z M' Z' : SSet.{u}}

/-- A map of simplicial sets is a covering when a simplex above is determined, uniquely, by the
simplex below and by its image under any simplicial operator. -/
def IsCovering (p : M ⟶ Z) : Prop :=
  ∀ ⦃d d' : SimplexCategoryᵒᵖ⦄ (θ : d ⟶ d') (z : Z.obj d) (x : M.obj d'),
    p.app d' x = Z.map θ z → ∃! s, p.app d s = z ∧ M.map θ s = x

/-- The image under an operator of the simplex of a map out of a standard simplex. -/
theorem map_yonedaEquiv {m n : ℕ} (w : Δ[n] ⟶ M) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    M.map θ.op (SSet.yonedaEquiv w) = w.app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm θ) :=
  (NatTrans.naturality_apply w θ.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))).symm.trans
    (congrArg _ (SSet.stdSimplex.objEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact Category.comp_id θ)))

/-- Simplices of a product with the same components are equal. -/
theorem pi_ext {ι : Type} {G : ι → SSet.{u}} {d : SimplexCategoryᵒᵖ} {a b : (∏ᶜ G).obj d}
    (h : ∀ i, (Pi.π G i).app d a = (Pi.π G i).app d b) : a = b := by
  obtain ⟨⟨k⟩⟩ := d
  refine SSet.yonedaEquiv.symm.injective (Limits.Pi.hom_ext _ _ fun i ↦
    SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact h i

namespace IsCovering

variable {p : M ⟶ Z} (hp : IsCovering p) {p' : M' ⟶ Z'} (hp' : IsCovering p')
include hp

/-- Two simplices with the same image and one common image under an operator are equal. -/
theorem eq_of_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') {s t : M.obj d}
    (h : p.app d s = p.app d t) (hθ : M.map θ s = M.map θ t) : s = t :=
  (hp θ (p.app d t) (M.map θ t) (NatTrans.naturality_apply p θ t)).unique ⟨h, hθ⟩ ⟨rfl, rfl⟩

/-- A covering is a Kan fibration. -/
theorem fibration : Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  let q := SSet.yonedaEquiv v
  let f := fun k (hk : k ≠ i) ↦ SSet.yonedaEquiv (SSet.horn.ι i k hk ≫ u)
  have hq : ∀ k hk, p.app _ (f k hk) = Z.δ k q := fun k hk ↦ by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, sq.w,
      SSet.horn.ι_ι_assoc]
  obtain ⟨k₀, hk₀⟩ := exists_ne i
  obtain ⟨s, ⟨hsq, hs⟩, -⟩ := hp (SimplexCategory.δ k₀).op q (f k₀ hk₀) (hq k₀ hk₀)
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm s, fac_left := SSet.horn.hom_ext' fun k hk ↦ ?_,
             fac_right := ?_ }⟩⟩
  · rw [SSet.horn.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    obtain ⟨c₀, hc₀⟩ := Fin.exists_succAbove_eq (y := k₀) (x := i) hk₀.symm
    obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (y := k) (x := i) hk.symm
    refine hp.eq_of_map (SimplexCategory.const ⦋0⦌ ⦋n⦌ c).op
      (((NatTrans.naturality_apply p _ s).trans (congrArg (Z.δ k) hsq)).trans (hq k hk).symm) ?_
    let e := fun (a : Fin (n + 2)) (ha : a ≠ i) (b : Fin (n + 1)) ↦
      (SSet.horn.ι i a ha).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ b))
    have he : ∀ a ha b, (e a ha b).1 = SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (a.succAbove b)) := fun a ha b ↦
      (NatTrans.congr_app (SSet.horn.ι_ι i a ha) (op ⦋0⦌) |> fun h ↦
        ConcreteCategory.congr_hom h _).trans rfl
    have hv : ∀ a ha b, M.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ b).op (f a ha) =
        u.app (op ⦋0⦌) (e a ha b) := fun a ha b ↦
      map_yonedaEquiv (SSet.horn.ι i a ha ≫ u) (SimplexCategory.const ⦋0⦌ ⦋n⦌ b)
    have hd : ∀ a b, M.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ b).op (M.δ a s) =
        M.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (a.succAbove b)).op s := fun a b ↦ by
      rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
      rfl
    have heq : e k hk c = e k₀ hk₀ c₀ := Subtype.ext (by rw [he, he, hc, hc₀])
    refine ((hd k c).trans (Eq.trans ?_ (hd k₀ c₀).symm)).trans ?_
    · rw [hc, hc₀]
    · rw [show M.δ k₀ s = f k₀ hk₀ from hs, hv, hv, heq]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans hsq

/-- The source of a covering of a Kan complex is a Kan complex. -/
theorem kanComplex [SSet.KanComplex Z] : SSet.KanComplex M :=
  have := hp.fibration
  CobordismProgram.kanComplex_of_fibration p

/-- A covering bijective on vertices is an isomorphism. -/
theorem isIso_of_bijective (h : Function.Bijective (p.app (op ⦋0⦌))) : IsIso p := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d ↦ (isIso_iff_bijective _).2 ?_
  let θ : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  refine ⟨fun s t e ↦ hp.eq_of_map θ e (h.1 ?_), fun z ↦ ?_⟩
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, e]
  · obtain ⟨x, hx⟩ := h.2 (Z.map θ z)
    obtain ⟨s, ⟨hs, -⟩, -⟩ := hp θ z x hx
    exact ⟨s, hs⟩

include hp'

/-- A square of coverings that is bijective on the fibres over vertices is a pullback. -/
theorem isPullback {φ : M ⟶ M'} {f : Z ⟶ Z'} (w : φ ≫ p' = p ≫ f)
    (h : ∀ (z : Z _⦋0⦌) (x : M' _⦋0⦌), p'.app _ x = f.app _ z →
      ∃! s, p.app _ s = z ∧ φ.app _ s = x) :
    IsPullback φ p p' f := by
  have hw : ∀ d s, p'.app d (φ.app d s) = f.app d (p.app d s) := fun d s ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app w d) s
  refine IsPullback.of_forall_isPullback_app fun d ↦ ?_
  let θ : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app w d, fun s t hst ↦ hp.eq_of_map θ hst.2 ?_, fun x z hxz ↦ ?_⟩
  · refine (h (p.app _ (M.map θ t)) (φ.app _ (M.map θ t)) (hw _ _)).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hst.2]
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hst.1]
  · obtain ⟨s₀, ⟨hs₀, hs₀'⟩, -⟩ := h (Z.map θ z) (M'.map θ x) (by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxz])
    obtain ⟨s, ⟨hs, hsθ⟩, -⟩ := hp θ z s₀ hs₀
    refine ⟨s, hp'.eq_of_map θ ((hw d s).trans ((congrArg _ hs).trans hxz.symm)) ?_, hs⟩
    rw [← NatTrans.naturality_apply, hsθ, hs₀']

/-- The product of two coverings is a covering. -/
theorem tensorHom : IsCovering (p ⊗ₘ p') := by
  intro d d' θ z x hx
  obtain ⟨s, ⟨hs, hs'⟩, hu⟩ := hp θ z.1 x.1 (congrArg Prod.fst hx)
  obtain ⟨t, ⟨ht, ht'⟩, hu'⟩ := hp' θ z.2 x.2 (congrArg Prod.snd hx)
  exact ⟨(s, t), ⟨Prod.ext hs ht, Prod.ext hs' ht'⟩, fun y hy ↦
    Prod.ext (hu y.1 ⟨congrArg Prod.fst hy.1, congrArg Prod.fst hy.2⟩)
      (hu' y.2 ⟨congrArg Prod.snd hy.1, congrArg Prod.snd hy.2⟩)⟩

omit hp hp'

/-- A product of coverings is a covering. -/
theorem pi {ι : Type} {F F' : ι → SSet.{u}} {q : ∀ i, F i ⟶ F' i}
    (hq : ∀ i, IsCovering (q i)) : IsCovering (Limits.Pi.map q) := by
  intro d d' θ z x hx
  have hπ : ∀ {d : SimplexCategoryᵒᵖ} (i : ι) (y : (∏ᶜ F).obj d),
      (Pi.π F' i).app d ((Limits.Pi.map q).app d y) = (q i).app d ((Pi.π F i).app d y) :=
    fun {d} i y ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Pi.map_π q i) d) y
  have ext := @pi_ext ι
  choose s hs hu using fun i ↦ hq i θ ((Pi.π F' i).app d z) ((Pi.π F i).app d' x) (by
    rw [← hπ, hx, NatTrans.naturality_apply])
  obtain ⟨⟨k⟩⟩ := d
  let t : (∏ᶜ F) _⦋k⦌ := SSet.yonedaEquiv (Pi.lift fun i ↦ SSet.yonedaEquiv.symm (s i))
  have ht : ∀ i, (Pi.π F i).app _ t = s i := fun i ↦ by
    rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
  refine ⟨t, ⟨ext fun i ↦ ?_, ext fun i ↦ ?_⟩, fun y ⟨hy, hy'⟩ ↦ ext fun i ↦ ?_⟩
  · rw [hπ, ht]
    exact (hs i).1
  · rw [NatTrans.naturality_apply, ht]
    exact (hs i).2
  · rw [ht]
    exact hu i _ ⟨by rw [← hπ, hy], by rw [← NatTrans.naturality_apply, hy']⟩

end IsCovering

/-- A weak equivalence of Kan complexes pulls back along a Kan fibration to a weak
equivalence. -/
theorem isWeakEquivalence_of_isPullback {φ : M ⟶ M'} {p : M ⟶ Z} {p' : M' ⟶ Z'} {f : Z ⟶ Z'}
    [Fibration p'] (sq : IsPullback φ p p' f) (hf : IsWeakEquivalence f) [SSet.KanComplex Z]
    [SSet.KanComplex Z'] : IsWeakEquivalence φ := by
  have := CobordismProgram.kanComplex_of_fibration p'
  have h := (isWeakEquivalence_hoPullback_lift_of_isPullback sq).comp
    (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hf p')
  rwa [hoPullback.lift_snd] at h

/-- A homotopy fibre product of composites over the same base is the strict pullback of the
product of the first maps. -/
theorem isPullback_hoPullback_map_fst_snd {X Y X' Y' B : SSet.{u}} (a : X' ⟶ X) (b : Y' ⟶ Y)
    (f : X ⟶ B) (g : Y ⟶ B) :
    IsPullback (lift (hoPullback.fst (a ≫ f) (b ≫ g)) (hoPullback.snd (a ≫ f) (b ≫ g)))
      (hoPullback.map a b (𝟙 B) (Category.comp_id _) (Category.comp_id _)) (a ⊗ₘ b)
      (lift (hoPullback.fst f g) (hoPullback.snd f g)) := by
  refine ⟨⟨by ext : 1 <;> simp⟩, ⟨?_⟩⟩
  let S := PullbackCone (a ⊗ₘ b) (lift (hoPullback.fst f g) (hoPullback.snd f g))
  have h₀ : ∀ s : S, s.fst ≫ fst _ _ ≫ a = s.snd ≫ hoPullback.fst f g := fun s ↦ by
    simpa using congrArg (· ≫ fst _ _) s.condition
  have h₁ : ∀ s : S, s.fst ≫ snd _ _ ≫ b = s.snd ≫ hoPullback.snd f g := fun s ↦ by
    simpa using congrArg (· ≫ snd _ _) s.condition
  refine PullbackCone.IsLimit.mk _ (fun s ↦ hoPullback.mk (s.fst ≫ fst _ _) (s.fst ≫ snd _ _)
    (s.snd ≫ hoPullback.path f g) ?_ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m e₁ e₂ ↦ ?_)
  · simp only [Category.assoc, reassoc_of% h₀ s, hoPullback.condition₀]
  · simp only [Category.assoc, reassoc_of% h₁ s, hoPullback.condition₁]
  · ext : 1 <;> simp
  · refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [h₀, h₁]
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [← e₁]
    · simp [← e₁]
    · simp [← e₂]

end BraidedDualizability.FramedPart
