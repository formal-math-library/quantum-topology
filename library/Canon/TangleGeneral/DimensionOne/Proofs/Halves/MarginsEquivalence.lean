import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Margins

/-!
# Forgetting the margins is a weak equivalence

The formula for admissible radii gives a section of the map that forgets the radii, natural in
pullbacks along maps of simplices, and convex combinations join given admissible radii to those
of the formula.

## Main definitions

* `TangleGeneral.DimensionOne.marginSection a K`: the radii given by the formula.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_marginForget_app`: forgetting the radii is a
  weak equivalence at each multi-index.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
  HigherBord HigherTangle HigherCat
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex)
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {X : Type} [TopologicalSpace X] {d l m k : ℕ} {K : Fin d → SimplexCategory}
  {L : Fin (k + 0) → SimplexCategory}
  {a : C(X, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}

/-- The radii of the formula, next to the colours. -/
def addRadii (I : ∀ i, IntSimplex (K i).len l) (τ : ColouredSpread X K l)
    (hτ : τ.uncolour.Fits I) : ColouredSpread (X × ℝ) K l :=
  recolour τ fun x ↦ x.1.prodMk (safeRadiusMap I τ.uncolour hτ x.2)

/-- The radii of the formula have margins. -/
theorem hasMargins_addRadii {I : ∀ i, IntSimplex (K i).len l} {τ : ColouredSpread X K l}
    (hτ : τ.uncolour.Fits I) : HasMargins I (addRadii I τ hτ) := by
  have hmem : ∀ {x : C(ExtSimplex l, X) × (ExtCurve d l × DeltaN.Cell K)},
      x ∈ τ.points → x.2 ∈ τ.uncolour.points := fun {x} hx ↦
    ColouredSpread.mem_uncolour.2 ⟨x.1, hx⟩
  refine ⟨fun z hz ↦ ?_, fun z hz s ↦ ?_, fun z hz s ↦ ?_, fun z hz s i j ↦ ?_,
      fun z hz z' hz' hne s ↦ ?_⟩ <;>
    obtain ⟨x, hx, rfl⟩ := mem_recolour.1 hz
  · change ExtSimplex.IsSmooth fun s ↦ safeRadiusMap I τ.uncolour hτ x.2 s
    rw [funext (safeRadiusMap_apply I hτ (hmem hx))]
    exact isSmooth_safeRadius hτ (hmem hx)
  · change 0 < safeRadiusMap I τ.uncolour hτ x.2 s
    rw [safeRadiusMap_apply I hτ (hmem hx)]
    exact safeRadius_pos _ s
  · change safeRadiusMap I τ.uncolour hτ x.2 s ≤ 1 / 2
    rw [safeRadiusMap_apply I hτ (hmem hx)]
    exact safeRadius_le_half _ s
  · change safeRadiusMap I τ.uncolour hτ x.2 s < _ ∧ safeRadiusMap I τ.uncolour hτ x.2 s < _
    rw [safeRadiusMap_apply I hτ (hmem hx)]
    exact safeRadius_lt_wall hτ (hmem hx) i s j
  · obtain ⟨y, hy, rfl⟩ := mem_recolour.1 hz'
    change safeRadiusMap I τ.uncolour hτ x.2 s + safeRadiusMap I τ.uncolour hτ y.2 s < _
    rw [safeRadiusMap_apply I hτ (hmem hx), safeRadiusMap_apply I hτ (hmem hy)]
    refine safeRadius_add_lt (hmem hx) (hmem hy) (fun e ↦ hne ?_) s
    rw [τ.eq_of_toFun_eq x hx y hy s
      (congrArg (fun b : ExtCurve d l × DeltaN.Cell K ↦ b.1.toFun s) e)]

/-- The radii of the formula commute with pullbacks. -/
theorem addRadii_spatial (I : ∀ i, IntSimplex (K i).len l) (τ : ColouredSpread X K l)
    (hτ : τ.uncolour.Fits I) (f : Fin (m + 1) → Fin (l + 1))
    (hτ' : (τ.spatial f).uncolour.Fits fun i ↦ (I i).spatial f) :
    (addRadii I τ hτ).spatial f = addRadii (fun i ↦ (I i).spatial f) (τ.spatial f) hτ' := by
  refine recolour_spatial τ _ _ f fun x hx ↦ ContinuousMap.ext fun s ↦ Prod.ext rfl ?_
  change safeRadiusMap I τ.uncolour hτ x.2 (ExtSimplex.map f s) = safeRadiusMap _ _ hτ' _ s
  rw [safeRadiusMap_apply I hτ (ColouredSpread.mem_uncolour.2 ⟨x.1, hx⟩),
    safeRadiusMap_apply _ hτ'
      (ColouredSpread.mem_uncolour.2 ⟨_, ColouredSpread.mem_spatial.2 ⟨x, hx, rfl⟩⟩),
    ColouredSpread.uncolour_spatial]
  exact (safeRadius_spatial f _ s).symm

/-- Mixed radii commute with pullbacks. -/
theorem mixRadii_spatial (I : ∀ i, IntSimplex (K i).len l) (c : Fin (l + 1) → ℝ)
    (τ : ColouredSpread (X × ℝ) K l) (hτ : τ.uncolour.Fits I) (f : Fin (m + 1) → Fin (l + 1))
    (hτ' : (τ.spatial f).uncolour.Fits fun i ↦ (I i).spatial f) :
    (mixRadii I c τ hτ).spatial f =
      mixRadii (fun i ↦ (I i).spatial f) (c ∘ f) (τ.spatial f) hτ' := by
  refine recolour_spatial τ _ _ f fun x hx ↦ ContinuousMap.ext fun s ↦ Prod.ext rfl ?_
  change (1 - Real.smoothTransition (ExtSimplex.affine c (ExtSimplex.map f s))) *
      safeRadiusMap I τ.uncolour hτ x.2 (ExtSimplex.map f s) +
    Real.smoothTransition (ExtSimplex.affine c (ExtSimplex.map f s)) *
      (x.1 (ExtSimplex.map f s)).2 =
    (1 - Real.smoothTransition (ExtSimplex.affine (c ∘ f) s)) * safeRadiusMap _ _ hτ' _ s +
      Real.smoothTransition (ExtSimplex.affine (c ∘ f) s) * (x.1 (ExtSimplex.map f s)).2
  rw [ExtSimplex.affine_map, safeRadiusMap_apply I hτ (ColouredSpread.mem_uncolour.2 ⟨x.1, hx⟩),
    safeRadiusMap_apply _ hτ'
      (ColouredSpread.mem_uncolour.2 ⟨_, ColouredSpread.mem_spatial.2 ⟨x, hx, rfl⟩⟩),
    ColouredSpread.uncolour_spatial, safeRadius_spatial]
  rfl

/-- With weight zero the radii are those of the formula. -/
theorem mixRadii_zero (I : ∀ i, IntSimplex (K i).len l) (τ : ColouredSpread (X × ℝ) K l)
    (hτ : τ.uncolour.Fits I) {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 0)
    (hτ' : (recolour τ fun x ↦ ContinuousMap.fst.comp x.1).uncolour.Fits I) :
    mixRadii I c τ hτ = addRadii I (recolour τ fun x ↦ ContinuousMap.fst.comp x.1) hτ' := by
  obtain rfl : c = fun _ ↦ 0 := funext hc
  refine ColouredSpread.ext_uncolour
    (by rw [mixRadii, addRadii, uncolour_recolour, uncolour_recolour, uncolour_recolour])
    fun b u v hu hv ↦ ?_
  obtain ⟨x, hx, e⟩ := mem_recolour.1 hu
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  obtain ⟨_, hy, e'⟩ := mem_recolour.1 hv
  obtain ⟨y, hy', rfl⟩ := mem_recolour.1 hy
  obtain ⟨rfl, e'⟩ := Prod.ext_iff.1 e'
  obtain rfl : y = x := Prod.ext (τ.colour_eq ((show y.2 = x.2 from e') ▸ hy') hx) e'
  refine ContinuousMap.ext fun s ↦ Prod.ext rfl ?_
  change (1 - Real.smoothTransition (ExtSimplex.affine (fun _ ↦ (0 : ℝ)) s)) *
      safeRadiusMap I τ.uncolour hτ y.2 s +
    Real.smoothTransition (ExtSimplex.affine (fun _ ↦ (0 : ℝ)) s) * (y.1 s).2 =
    safeRadiusMap I _ hτ' y.2 s
  rw [ExtSimplex.affine_zero, Real.smoothTransition.zero]
  simp [uncolour_recolour]

/-- With weight one the radii are the given ones. -/
theorem mixRadii_one (I : ∀ i, IntSimplex (K i).len l) (τ : ColouredSpread (X × ℝ) K l)
    (hτ : τ.uncolour.Fits I) {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 1) :
    mixRadii I c τ hτ = τ := by
  obtain rfl : c = fun _ ↦ 1 := funext hc
  refine ColouredSpread.ext_uncolour (uncolour_recolour _ _) fun b u v hu hv ↦ ?_
  obtain ⟨x, hx, e⟩ := mem_recolour.1 hu
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  obtain rfl := τ.colour_eq hx hv
  refine ContinuousMap.ext fun s ↦ Prod.ext rfl ?_
  change (1 - Real.smoothTransition (ExtSimplex.affine (fun _ ↦ (1 : ℝ)) s)) *
      safeRadiusMap I τ.uncolour hτ x.2 s +
    Real.smoothTransition (ExtSimplex.affine (fun _ ↦ (1 : ℝ)) s) * (x.1 s).2 = (x.1 s).2
  rw [ExtSimplex.affine_one, Real.smoothTransition.one]
  ring

/-- The tangle of radii given by the formula has margins. -/
theorem mem_marginSub_addRadii (σ : LabelledSimplex a (fun i ↦ (L i).len) l) :
    HasMargins σ.I (toColouredSpread (ofColouredSpread (withRadius a) σ.I
      (addRadii σ.I (toColouredSpread σ) (fits_toColouredSpread σ))
      (by rw [addRadii, uncolour_recolour]; exact fits_toColouredSpread σ))) := by
  rw [toColouredSpread_ofColouredSpread]
  exact hasMargins_addRadii _

variable (a) in
/-- **The radii given by the formula**, as a map at a multi-index. -/
def marginSection (L : Fin (k + 0) → SimplexCategory) :
    (Labels.Labelled a).obj (op L) ⟶ (marginSub a).toDiagram.obj (op L) where
  app _ := TypeCat.ofHom fun σ ↦ ⟨ofColouredSpread (withRadius a) σ.I
      (addRadii σ.I (toColouredSpread σ) (fits_toColouredSpread σ))
      (by rw [addRadii, uncolour_recolour]; exact fits_toColouredSpread σ),
    mem_marginSub_addRadii σ⟩
  naturality N N' f := by
    ext σ : 3
    refine Subtype.ext (eq_of_toColouredSpread_eq rfl ?_)
    refine (toColouredSpread_ofColouredSpread _ _ _).trans ?_
    refine Eq.trans ?_ ((toColouredSpread_spatial _ f.unop.toOrderHom).trans
      (congrArg (ColouredSpread.spatial f.unop.toOrderHom)
        (toColouredSpread_ofColouredSpread _ _ _))).symm
    refine Eq.trans ?_ (addRadii_spatial σ.I (toColouredSpread σ) (fits_toColouredSpread σ)
      f.unop.toOrderHom (toColouredSpread_spatial σ f.unop.toOrderHom ▸
        fits_toColouredSpread (σ.spatial f.unop.toOrderHom))).symm
    congr 1
    exact toColouredSpread_spatial σ f.unop.toOrderHom

/-- The radii of the formula forget to the given labels. -/
theorem marginSection_forget :
    marginSection a L ≫ (marginForget a).app (op L) = 𝟙 ((Labels.Labelled a).obj (op L)) := by
  refine SSet.hom_ext fun N ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine eq_of_toColouredSpread_eq rfl ((toColouredSpread_map_fst _).trans ?_)
  change recolour (toColouredSpread (ofColouredSpread (withRadius a)
    (LabelledSimplex.toPBordSimplex σ).I _ _)) _ = _
  rw [toColouredSpread_ofColouredSpread]
  refine ColouredSpread.ext_uncolour (by rw [uncolour_recolour, addRadii, uncolour_recolour]; rfl)
    fun b u v hu hv ↦ ?_
  obtain ⟨x, hx, e⟩ := mem_recolour.1 hu
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  obtain ⟨y, hy, rfl⟩ := mem_recolour.1 hx
  exact (toColouredSpread _).colour_eq hy hv

variable (a L) in
/-- The straight path from the radii of the formula to the given ones. -/
def marginHomotopy : SSet.Homotopy ((marginForget a).app (op L) ≫ marginSection a L)
    (𝟙 ((marginSub a).toDiagram.obj (op L))) where
  h :=
    { app := fun N => TypeCat.ofHom fun p ↦
        ⟨ofColouredSpread (withRadius a) p.1.1.I
          (mixRadii p.1.1.I (fun j ↦ (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ))
            (toColouredSpread p.1.1) (fits_toColouredSpread p.1.1))
          (by rw [mixRadii, uncolour_recolour]; exact fits_toColouredSpread p.1.1), by
          change HasMargins p.1.1.I _
          rw [toColouredSpread_ofColouredSpread]
          exact hasMargins_mixRadii _ _ _ p.1.2⟩
      naturality := fun N N' f => by
        ext p : 3
        refine Subtype.ext (eq_of_toColouredSpread_eq rfl ?_)
        refine (toColouredSpread_ofColouredSpread _ _ _).trans ?_
        refine Eq.trans ?_ ((toColouredSpread_spatial _ f.unop.toOrderHom).trans
          (congrArg (ColouredSpread.spatial f.unop.toOrderHom)
            (toColouredSpread_ofColouredSpread _ _ _))).symm
        refine Eq.trans ?_ (mixRadii_spatial p.1.1.I _ (toColouredSpread p.1.1)
          (fits_toColouredSpread p.1.1) f.unop.toOrderHom
          (toColouredSpread_spatial p.1.1 f.unop.toOrderHom ▸
            fits_toColouredSpread (p.1.1.spatial f.unop.toOrderHom))).symm
        congr 1
        exact toColouredSpread_spatial p.1.1 f.unop.toOrderHom }
  h₀ := by
    refine SSet.hom_ext fun N => ConcreteCategory.hom_ext _ _ fun σ => ?_
    refine Subtype.ext (eq_of_toColouredSpread_eq rfl ?_)
    refine (toColouredSpread_ofColouredSpread _ _ _).trans ?_
    refine (mixRadii_zero _ _ _ (fun _ ↦ Nat.cast_zero)
      (by rw [uncolour_recolour]; exact fits_toColouredSpread σ.1)).trans ?_
    refine Eq.trans ?_ (toColouredSpread_ofColouredSpread _ _ _).symm
    congr 1
    exact (toColouredSpread_map_fst σ.1).symm
  h₁ := by
    refine SSet.hom_ext fun N => ConcreteCategory.hom_ext _ _ fun σ => ?_
    refine Subtype.ext (eq_of_toColouredSpread_eq rfl ?_)
    exact (toColouredSpread_ofColouredSpread _ _ _).trans
      (mixRadii_one _ _ _ fun _ ↦ Nat.cast_one)
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- **Forgetting the radii is a weak equivalence at each multi-index.** -/
theorem isWeakEquivalence_marginForget_app (K : (Fin (k + 0) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((marginForget a).app K) :=
  isWeakEquivalence_of_homotopyInverse _ (marginSection a K.unop)
    (HomotopyClass.mk_eq_of_homotopy (marginHomotopy K.unop a))
    (congrArg HomotopyClass.mk marginSection_forget)

end TangleGeneral.DimensionOne
