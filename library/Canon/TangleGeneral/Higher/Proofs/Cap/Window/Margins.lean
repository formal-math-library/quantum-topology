import Canon.Lemmas.TangleGeneral.VertexHomotopy
import Canon.TangleGeneral.Higher.Proofs.Cap.Window.Centres
import Canon.TangleGeneral.Smoothing.Proofs.SmoothMargins

/-!
# The new families of the step of the caps squeeze to small bowls

At every level the fractions giving small bowls are margins of the new families of the step of
the caps, so families with chosen fractions map to them by a weak equivalence.  Squeezing by the
fractions, in steps which go from one to them, keeps a family new, with its centres and slot, and
so the squeeze to small bowls is homotopic to forgetting the fractions.

## Main definitions

* `TangleGeneral.Higher.windowMargins π J`: the margins.
* `TangleGeneral.Higher.squeezedNew`: the squeezed new families.
* `TangleGeneral.Higher.squeezeMap π J`: the squeeze by the chosen fractions.

## Main results

* `TangleGeneral.Higher.squeezeStep_zero`, `squeezeStep_one`: the squeeze is joined to forgetting
  the fractions.
* `TangleGeneral.Higher.isSmallBowl_squeezeMap`: its values are small bowls.
* `TangleGeneral.Higher.slot_squeezedNew`: slots are kept.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markedTangles markProj simplexMembers)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Generation (newPart slotAt side IsHorizontalIn)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
  {K : Fin (k + (n + 1)) → ℕ}

/-- Squeezes of equal families at equal centres by equal rates are equal. -/
theorem squeeze_congr {σ σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l}
    {c c' : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
    {h : IsBowlFamily (d := k + n) σ.toPBordSimplex c}
    {h' : IsBowlFamily (d := k + n) σ'.toPBordSimplex c'} {R R' : ExtSimplex l → ℝ}
    {hR : ExtSimplex.IsSmooth R} {hR' : ∀ s, R s ∈ Ioc (0 : ℝ) 1}
    {hS : ExtSimplex.IsSmooth R'} {hS' : ∀ s, R' s ∈ Ioc (0 : ℝ) 1}
    (e₁ : σ = σ') (e₂ : c = c') (e₃ : R = R') :
    squeeze σ h R hR hR' = squeeze σ' h' R' hS hS' := by
  subst e₁ e₂ e₃
  rfl

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {m m' : SimplexCategoryᵒᵖ}

section New

variable (z : (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial J : SSet.{0}).obj m)

/-- The centres pull back. -/
theorem capCentre_map (f : m ⟶ m') :
    capCentre (J := J)
        ((newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial J : SSet.{0}).map f z) =
      fun s ↦ capCentre (J := J) z (ExtSimplex.map f.unop.toOrderHom s) := funext fun s ↦
  ((isCentredStep_oneMinimumSub π).isPoint_iff_centre z _ _).1
    (((horizontalMarking _).isPoint_map f z.1 _ s).1
      ((isCentredStep_oneMinimumSub π).isPoint_centre
        ((newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial J : SSet.{0}).map f z) s))

variable (R : ExtSimplex m.unop.len → ℝ) (hR : ExtSimplex.IsSmooth R)
  (hR' : ∀ s, R s ∈ Ioc (0 : ℝ) 1)

/-- A new family squeezed by a rate. -/
def squeezedFamily : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (J.unop i).len) m.unop.len :=
  squeeze (capFamily z) (isBowlFamily_centre z) R hR hR'

/-- Squeezed new families are in the class and have marked points. -/
theorem squeezedFamily_mem :
    (squeezedFamily z R hR hR' : ((markedTangles π (Mark k n)).obj J).obj m) ∈
      (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial J).obj m := by
  have h := isBowlFamily_centre z
  have hs := isBowlFamily_squeeze (capFamily z) h R hR hR'
  refine ⟨⟨fun s ↦ ?_, fun s w hw e he ↦ ?_⟩, fun hun ↦ ?_⟩
  · exact isMarkedAt_cutDown (n := n + 1) (capFamily z)
      (squeezedIntervals (capFamily z) h R hR hR')
      (boxFamily_shrinkLast_subset (d := k + n) (fun s ↦ (hR' s).2) fun s ↦
        ⟨(h.mem_box s (Fin.last (k + n))).1.le, (h.mem_box s (Fin.last (k + n))).2.le⟩)
      (fun i j x hx _ h₁ h₂ ↦ h.cut_shrinkLast hR (fun s ↦ (hR' s).1) i j x hx h₁ h₂)
      (z.2.1.1 s)
  · have hcen : ∀ {e}, IsHorizontalIn (k := k + n)
        (simplexMembers (squeezedFamily z R hR hR') s).base e →
        e = ((0 : ℕ → ℝ), capCentre z s) := fun {e} he ↦ by
      obtain ⟨h0, hM, hh⟩ := (isHorizontalIn_stableTuple_iff (k := k + n)
        (squeezedFamily z R hR hR').toPBordSimplex s).1 he
      exact Prod.ext h0 (hs.eq_of_horizontal _ hM hh)
    refine ⟨fun hh ↦ (hcen hh).trans (hcen hw.1).symm, ?_⟩
    obtain ⟨-, hM⟩ := (mem_part_stableTuple_iff (squeezedFamily z R hR hR').toPBordSimplex s).1 he
    simpa [Generation.timeHeight, hcen hw.1] using hs.le _ hM
  · exact hun (capCentre z (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0)
      ⟨hs.mem _, fun v hv ↦ hs.centre_horizontal _ hv⟩

/-- The squeezed new family. -/
def squeezedNew : (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial J : SSet.{0}).obj m :=
  ⟨squeezedFamily z R hR hR', squeezedFamily_mem z R hR hR'⟩

/-- The squeeze keeps the centres. -/
theorem capCentre_squeezedNew :
    capCentre (J := J) (squeezedNew z R hR hR') = capCentre (J := J) z := funext fun s ↦ by
  have hs := isBowlFamily_squeeze (capFamily z) (isBowlFamily_centre z) R hR hR'
  exact (((isCentredStep_oneMinimumSub π).isPoint_iff_centre (squeezedNew z R hR hR') _ s).1
    ⟨hs.mem s, fun v hv ↦ hs.centre_horizontal s hv⟩).symm

/-- **The squeeze keeps the slots.** -/
theorem slot_squeezedNew :
    (isCentredStep_oneMinimumSub π).slot (squeezedNew z R hR hR') =
      (isCentredStep_oneMinimumSub π).slot z := by
  have h := isCentredStep_oneMinimumSub π
  let s : ExtSimplex m.unop.len := ExtSimplex.vertex 0
  refine Subtype.ext ?_
  rw [h.slot_eq _ (h.isPoint_centre _ s), h.slot_eq _ (h.isPoint_centre z s),
    show h.centre (squeezedNew z R hR hR') s = capCentre z s from
      congrFun (capCentre_squeezedNew z R hR hR') s]
  refine funext fun i ↦ congrArg (fun o : _ →o Fin 2 ↦ SimplexCategory.Hom.mk
    ((Fin.castOrderIso (Generation.two_eq_len i) :
      Fin 2 →o Fin ((HigherCat.cellIndex (k + (n + 1)) (k + (n + 1)) i).len + 1)).comp o))
      (OrderHom.ext _ _ (funext fun j ↦ ?_))
  show (if (squeezedIntervals (capFamily z) (isBowlFamily_centre z) R hR hR' i).b j s <
      capCentre z s i then (0 : Fin 2) else 1) =
    if ((capFamily z).I i).b j s < capCentre z s i then 0 else 1
  rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
  · have hiff : capCentre z s (Fin.last (k + n)) +
        R s * (((capFamily z).I (Fin.last (k + n))).b j s - capCentre z s (Fin.last (k + n))) <
          capCentre z s (Fin.last (k + n)) ↔
        ((capFamily z).I (Fin.last (k + n))).b j s < capCentre z s (Fin.last (k + n)) := by
      rw [add_lt_iff_neg_left, ← smul_eq_mul, smul_neg_iff_of_pos_left (hR' s).1, sub_neg]
    simp only [squeezedIntervals, shrinkLast, Function.update_self, shrinkTimes]
    exact if_congr hiff rfl rfl
  · simp only [squeezedIntervals, shrinkLast, Function.update_of_ne hi]

/-- **The squeeze pulls back.** -/
theorem map_squeezedNew (f : m ⟶ m') :
    (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial J : SSet.{0}).map f
        (squeezedNew z R hR hR') =
      squeezedNew ((newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial J : SSet.{0}).map f z)
        (R ∘ ExtSimplex.map f.unop.toOrderHom) (hR.comp_map _) fun _ ↦ hR' _ :=
  Subtype.ext <| (squeeze_spatial (capFamily z) (isBowlFamily_centre z) R hR hR'
    f.unop.toOrderHom).trans (squeeze_congr rfl (capCentre_map z f).symm rfl)

/-- Squeezing by small windows gives small bowls. -/
theorem isSmallBowl_squeezedNew (hsmall : ∀ s, IsSmallWindow (d := k + n)
      (capFamily z).toPBordSimplex (capCentre (J := J) z) s (R s)) :
    IsSmallBowl (d := k + n) (capFamily (squeezedNew z R hR hR')).toPBordSimplex
      (capCentre (J := J) (squeezedNew z R hR hR')) :=
  (capCentre_squeezedNew z R hR hR').symm ▸
    isSmallBowl_squeeze (capFamily z) (isBowlFamily_centre z) R hR hR' hsmall

/-- At rate one nothing changes. -/
theorem squeezedNew_eq_self (h1 : ∀ s, R s = 1) : squeezedNew z R hR hR' = z :=
  Subtype.ext (squeeze_of_forall_eq_one (capFamily z) (isBowlFamily_centre z) R hR hR' h1)

end New

variable (π J) in
/-- **The fractions giving small bowls, as margins.** -/
def windowMargins :
    SmoothMargins (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial J : SSet.{0}) ℝ where
  Allows _ z s R :=
    IsSmallWindow (d := k + n) (capFamily z).toPBordSimplex (capCentre (J := J) z) s R
  map_iff L L' f z s R := by
    rw [capCentre_map z f]
    exact (isBowlFamily_centre z).isSmallWindow_spatial_iff f.unop.toOrderHom s R
  isOpen _ z := (isBowlFamily_centre z).isOpen_isSmallWindow (hasPositiveHessians_centre z)
  convex _ z s :=
    (ordConnected_iff.2 fun _ hR _ hR' _ x hx ↦ (isBowlFamily_centre z).isSmallWindow_of_le hR'
      (hR.mem_Ioo.1.trans_le hx.1) hx.2).convex
  exists_allows _ z := (isBowlFamily_centre z).exists_isSmallWindow (hasPositiveHessians_centre z)

/-- A chosen fraction is at most one and positive. -/
theorem windowMargins_mem (z : (windowMargins π J).marked.obj m) (s : ExtSimplex m.unop.len) :
    z.1.2 s ∈ Ioc (0 : ℝ) 1 :=
  ⟨(z.2.2 s).mem_Ioo.1, (z.2.2 s).mem_Ioo.2.le⟩

variable (π J) in
/-- **The squeeze by the chosen fractions.** -/
def squeezeMap : (windowMargins π J).marked ⟶
    (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial J : SSet.{0}) where
  app m := ↾fun z ↦ squeezedNew z.1.1 z.1.2 z.2.1 (windowMargins_mem z)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    exact (map_squeezedNew (J := J) z.1.1 z.1.2 z.2.1 (windowMargins_mem z) f).symm

/-- The squeeze by the rates between one and the chosen fractions, by the values at the
vertices. -/
def squeezeStep (w : Fin (m.unop.len + 1) → ℝ) (z : (windowMargins π J).marked.obj m) :
    (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial J : SSet.{0}).obj m :=
  squeezedNew z.1.1 (rampRate w z.1.2) (isSmooth_rampRate w z.2.1)
    fun s ↦ rampRate_mem w (windowMargins_mem z s)

/-- The steps pull back. -/
theorem map_squeezeStep (f : m ⟶ m') (w : Fin (m.unop.len + 1) → ℝ)
    (z : (windowMargins π J).marked.obj m) :
    (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial J : SSet.{0}).map f
        (squeezeStep w z) =
      squeezeStep (w ∘ f.unop.toOrderHom) ((windowMargins π J).marked.map f z) :=
  (map_squeezedNew (J := J) z.1.1 _ _ _ f).trans
    (Subtype.ext (squeeze_congr rfl rfl (funext fun s ↦ rampRate_map _ _ _ s)))

/-- The steps start at the family. -/
theorem squeezeStep_zero (z : (windowMargins π J).marked.obj m) :
    squeezeStep (fun _ ↦ 0) z = z.1.1 :=
  squeezedNew_eq_self (J := J) z.1.1 _ _ _ (rampRate_zero _)

/-- They end at the squeeze. -/
theorem squeezeStep_one (z : (windowMargins π J).marked.obj m) :
    squeezeStep (fun _ ↦ 1) z = squeezedNew z.1.1 z.1.2 z.2.1 (windowMargins_mem z) :=
  Subtype.ext (squeeze_congr rfl rfl (funext (rampRate_one _)))

/-- **The squeezed families are small bowls.** -/
theorem isSmallBowl_squeezeMap (z : (windowMargins π J).marked.obj m) :
    IsSmallBowl (d := k + n) (capFamily ((squeezeMap π J).app m z)).toPBordSimplex
      (capCentre (J := J) ((squeezeMap π J).app m z)) :=
  isSmallBowl_squeezedNew z.1.1 z.1.2 z.2.1 (windowMargins_mem z) z.2.2

end TangleGeneral.Higher
