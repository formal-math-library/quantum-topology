/-
Ribbon graphs turned upside down into the reversed bordism.
-/
import Canon.DGGPR.Proofs.Operations.Basic
import Canon.Lemmas.RibbonGraph.Assembly
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.TurnedDiagram
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Cohandle

/-!
# Graphs in reversed bordisms

A graph of a bordism is turned over by the reflection of the height of the cube.  The turned graph
lies in the bordism with the opposite orientation, which goes back between the same surfaces: its
ribbons run against those of the graph, with the same colours and framings, and each coupon has
its two bases exchanged and is coloured by a given morphism the other way.

## Main results

* `BordismPresentation.ModularFunctor.exists_turnedGraph`: the turned graph and its figure.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Filter Function
open CGP.UnitBall
  (flipHeight contDiff_flipHeight flipHeight_flipHeight flipHeight_mem_openCube
    preservesAt_neg_flipHeight)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ends of a turned graph. -/
theorem isProductEnd_turned {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {top : Bool} {x : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
    (h : IsProductEnd c N φ top x p) :
    IsProductEnd c (flipHeight ⁻¹' N) (φ ∘ flipHeight) (!top) x p := by
  obtain ⟨hc, hs, g, k, U, δ, hU, hxU, hδ, hk, hk', hlim, hg, hgv, hφ⟩ := h
  refine ⟨hc, hs, g, fun u => 1 - k u, U, δ, hU, hxU, hδ, continuousOn_const.sub hk,
    fun u hu => ⟨by linarith [(hk' u hu).2], by linarith [(hk' u hu).1]⟩, ?_, hg, hgv,
    fun w hw u hu => ?_⟩
  · have e : level (!top) = 1 - level top := by cases top <;> simp [level]
    rw [e]
    exact tendsto_const_nhds.sub hlim
  · simpa [flipHeight] using hφ w hw u hu

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- **Turning a graph over.** A graph whose coupons are all coloured from `A'.right` to `A'.left`
has a turned graph in the reversed bordism, in which they are coloured by `A'`. -/
theorem exists_turnedGraph (K : CobordismGraph (S := S) (S' := S') W) (A' : Arrow C)
    (hA : ∀ w ∈ K.figure.2, w.2.right = A'.left ∧ w.2.left = A'.right) :
    ∃ K' : CobordismGraph (S := S') (S' := S) (BordismB.reverse W),
      K'.figure =
        (negTangent '' K.figure.1, (fun w => (w.1 ∘ turnSquare, A')) '' K.figure.2) := by
  classical
  set D := K.diagram
  have hmem : ∀ c, ∀ q : unitSquare, D.plaque c q.1 ∈ K.nhd := fun c q =>
    K.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩),
      D.plaque_mem_openCube c q.1 q.2⟩
  have hne : ∀ _c : Fin D.graph.coupons, K.nhd.Nonempty := fun c =>
    ⟨_, hmem c ⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩⟩⟩
  have hobj : ∀ c, D.graph.baseColour D.colouring.ribbon c true = A'.left ∧
      D.graph.baseColour D.colouring.ribbon c false = A'.right := fun c =>
    hA (K.chart (hne c) ∘ unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c))
      ((K.mem_figure_snd_iff _).2 ⟨hne c, _, mem_range_self c, rfl, IsSameCoupon.refl _⟩)
  let g : ∀ c, D.graph.baseColour D.colouring.ribbon c true ⟶
      D.graph.baseColour D.colouring.ribbon c false :=
    fun c => eqToHom (hobj c).1 ≫ A'.hom ≫ eqToHom (hobj c).2.symm
  have hne' : ∀ {h : (flipHeight ⁻¹' K.nhd).Nonempty}, K.nhd.Nonempty := fun {h} =>
    h.elim fun p hp => ⟨flipHeight p, hp⟩
  let K' : CobordismGraph (S := S') (S' := S) (BordismB.reverse W) :=
    { bottom := K.top
      top := K.bottom
      diagram := turnedDiagram D g
      nhd := flipHeight ⁻¹' K.nhd
      chart := fun h => K.chart (hne' (h := h)) ∘ flipHeight
      isOpen_nhd := K.isOpen_nhd.preimage contDiff_flipHeight.continuous
      support_subset_nhd := by
        rintro p ⟨hp | hp, hc⟩
        · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
          exact K.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨r, s, hs,
            (flipHeight_flipHeight _).symm⟩), flipHeight_mem_openCube hc⟩
        · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
          show flipHeight (flipHeight _) ∈ K.nhd
          rw [flipHeight_flipHeight]
          exact hmem c ⟨_, flipSquare_mem hq⟩
      contMDiffOn_chart := fun h => (K.contMDiffOn_chart _).comp
        contDiff_flipHeight.contMDiff.contMDiffOn fun p hp => hp
      injOn_chart := fun h p hp p' hp' e =>
        (LeftInverse.injective flipHeight_flipHeight) (K.injOn_chart _ hp hp' e)
      preservesAt_chart := fun h p hp =>
        (Manifold.Orientation.preservesAt_neg_neg_iff.2 (K.preservesAt_chart _ _ hp)).comp
          (preservesAt_neg_flipHeight p) (K.mdifferentiableAt_chart _ hp)
          (hasFDerivAt_flipHeight p).differentiableAt.mdifferentiableAt
      bottom_end := fun x hx => by
        obtain ⟨p, hp, h, hprod⟩ := K.top_end x hx
        exact ⟨p, hp, ⟨_, show flipHeight (flipHeight h.choose) ∈ K.nhd by
          rw [flipHeight_flipHeight]; exact h.choose_spec⟩, isProductEnd_turned hprod⟩
      marks_bottom := fun p hp => by
        obtain ⟨x, hx, h, hprod⟩ := K.marks_top p hp
        exact ⟨x, hx, ⟨_, show flipHeight (flipHeight h.choose) ∈ K.nhd by
          rw [flipHeight_flipHeight]; exact h.choose_spec⟩, isProductEnd_turned hprod⟩
      top_end := fun x hx => by
        obtain ⟨p, hp, h, hprod⟩ := K.bottom_end x hx
        exact ⟨p, hp, ⟨_, show flipHeight (flipHeight h.choose) ∈ K.nhd by
          rw [flipHeight_flipHeight]; exact h.choose_spec⟩, isProductEnd_turned hprod⟩
      marks_top := fun p hp => by
        obtain ⟨x, hx, h, hprod⟩ := K.marks_bottom p hp
        exact ⟨x, hx, ⟨_, show flipHeight (flipHeight h.choose) ∈ K.nhd by
          rw [flipHeight_flipHeight]; exact h.choose_spec⟩, isProductEnd_turned hprod⟩ }
  refine ⟨K', Prod.ext ?_ ?_⟩
  · have key : ∀ h, ∀ w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, w.1 ∈ K.nhd →
        pushPoint (K.chart h ∘ flipHeight)
            (flipHeight w.1, -turnVec w.2.1, turnVec w.2.2.1, w.2.2.2) =
          negTangent (pushPoint (K.chart h) w) := fun h w hw =>
      pushPoint_comp_flipHeight (K.mdifferentiableAt_chart h hw)
    ext z
    constructor
    · intro hz
      obtain ⟨h, w, hw, hc, rfl⟩ := (K'.mem_figure_fst_iff z).1 hz
      obtain ⟨w₀, hw₀, rfl⟩ := (congrArg Prod.fst (figure_turnedDiagram D g)).le hw
      have hc₀ : w₀.1 ∈ openCube := by
        simpa only [flipHeight_flipHeight] using flipHeight_mem_openCube hc
      have hN := K.support_subset_nhd ⟨D.mem_support_of_mem_figure_fst hw₀, hc₀⟩
      exact ⟨_, (K.mem_figure_fst_iff _).2 ⟨⟨_, hN⟩, w₀, hw₀, hc₀, rfl⟩, (key _ w₀ hN).symm⟩
    · rintro ⟨_, hz, rfl⟩
      obtain ⟨h, w₀, hw₀, hc₀, rfl⟩ := (K.mem_figure_fst_iff _).1 hz
      have hN := K.support_subset_nhd ⟨D.mem_support_of_mem_figure_fst hw₀, hc₀⟩
      exact (K'.mem_figure_fst_iff _).2 ⟨⟨flipHeight w₀.1,
          show flipHeight (flipHeight w₀.1) ∈ K.nhd by rw [flipHeight_flipHeight]; exact hN⟩, _,
        (congrArg Prod.fst (figure_turnedDiagram D g)).ge (mem_image_of_mem _ hw₀),
        flipHeight_mem_openCube hc₀, key h w₀ hN⟩
  · have hcomp : ∀ h c, (K.chart h ∘ flipHeight) ∘
        (flipHeight ∘ unitSquare.domRestrict (D.plaque c) ∘ turnSquare) =
          (K.chart h ∘ unitSquare.domRestrict (D.plaque c)) ∘ turnSquare := fun h c =>
      funext fun q => congrArg (K.chart h) (flipHeight_flipHeight _)
    have hg : ∀ c, Arrow.mk (g c) = A' := fun c => Assembly.arrow_mk_eqToHom _ _ _
    ext z
    constructor
    · intro hz
      obtain ⟨h, w, hw, h₁, h₂⟩ := (K'.mem_figure_snd_iff z).1 hz
      obtain ⟨c, rfl⟩ := (congrArg Prod.snd (figure_turnedDiagram D g)).le hw
      refine ⟨(z.1 ∘ turnSquare, Arrow.mk (D.colouring.coupon c)),
        (K.mem_figure_snd_iff _).2 ⟨hne c, _, mem_range_self c, rfl, ?_⟩, ?_⟩
      · have h₃ := isSameCoupon_comp_turnSquare ((hcomp _ c) ▸ h₂)
        refine IsSameCoupon.trans ?_ h₃
        exact (congrArg (IsSameCoupon _) (funext fun q =>
          congrArg _ (turnSquare_turnSquare q))).mpr (IsSameCoupon.refl _)
      · exact Prod.ext (funext fun q => congrArg z.1 (turnSquare_turnSquare q))
          ((hg c).symm.trans h₁.symm)
    · rintro ⟨w₀, hw₀, rfl⟩
      obtain ⟨h, w, hw, -, h₂⟩ := (K.mem_figure_snd_iff w₀).1 hw₀
      obtain ⟨c, rfl⟩ := hw
      refine (K'.mem_figure_snd_iff _).2 ⟨⟨flipHeight (D.plaque c (0, 0)),
          show flipHeight (flipHeight _) ∈ K.nhd by
            rw [flipHeight_flipHeight]
            exact hmem c ⟨_, left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩⟩, _,
        (congrArg Prod.snd (figure_turnedDiagram D g)).ge (mem_range_self c), (hg c).symm, ?_⟩
      exact (hcomp h c).symm ▸ isSameCoupon_comp_turnSquare h₂

end BordismPresentation.ModularFunctor

end
