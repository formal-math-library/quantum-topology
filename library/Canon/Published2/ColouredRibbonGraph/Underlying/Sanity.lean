/-
Tests for embeddings of abstract ribbon graphs.
-/
import Canon.Lemmas.RibbonGraph.CouponCount
import Canon.Lemmas.RibbonGraph.ForkLoop
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.Lemmas.RibbonGraph.Theta
import Canon.Lemmas.Skein.RibbonSkein.Space
import Canon.Published2.ColouredRibbonGraph.Presented
import Canon.Published2.ColouredRibbonGraph.Underlying

/-!
# Tests for embeddings of abstract ribbon graphs

* Every ribbon graph in a manifold is an embedding of a coloured abstract ribbon graph, and the
  graph presented by a diagram in a coordinate cube is an embedding of the graph of the diagram.
* The colours of the ribbons and of the coupons and the number of the coupons of the abstract graph
  are those of the embedded one, and no base of a ribbon is free.
* Examples: the theta graph with any colours has an embedding into the 3-sphere, and an unknotted
  annulus is an embedding of an annulus of its colour, of no annulus of another colour and of no
  graph with a coupon.
-/

namespace Published2.ColouredRibbonGraph.UnderlyingSanity

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {Γ : RibbonGraphB}

/-- Test. Every ribbon graph in a manifold with a point is an embedding of some coloured abstract
ribbon graph. -/
theorem exists_isEmbeddingOf [Nonempty M] (T : InManifold C o) :
    ∃ (Γ : RibbonGraphB) (γ : Γ.Colouring C), IsEmbeddingOf T γ :=
  let ⟨P, hP⟩ := T.exists_graph_eq
  ⟨_, _, P, hP, rfl⟩

/-- Test. The ribbon graph which a diagram presents in an oriented coordinate cube is an embedding
of the coloured abstract ribbon graph of the diagram. -/
theorem isEmbeddingOf_presentedIn {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β)
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    IsEmbeddingOf (presentedIn hβ D) D.colouring :=
  ⟨InManifold.Drawing.mk D (interior (Icc 0 1)) β isOpen_interior
    ((support_subset_openCube_of_pts_eq_empty D rfl rfl).trans openCube_subset_interior_cube)
    hβ.1.contMDiffOn (hβ.2.2.mono interior_subset) fun p _ => hβ.2.1 p, rfl, rfl⟩

/-- Value. The colours of the ribbons and annuli of `T` are the colours of the abstract ones. -/
theorem ribbon_colours {T : InManifold C o} {γ : Γ.Colouring C} (h : IsEmbeddingOf T γ) :
    (fun z => z.2.2.2) '' T.strands = range γ.ribbon := by
  obtain ⟨P, rfl, hP⟩ := h
  obtain ⟨rfl, hP⟩ := Sigma.mk.inj hP
  obtain rfl := eq_of_heq hP
  refine (image_image _ _ _).trans (subset_antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨r, s, -, a, -, b, -, c, rfl⟩, rfl⟩
    exact ⟨r, rfl⟩
  · rintro _ ⟨r, rfl⟩
    exact ⟨_, ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- Value. The colours of the coupons of `T` are the colours of the abstract ones. -/
theorem coupon_colours {T : InManifold C o} {γ : Γ.Colouring C} (h : IsEmbeddingOf T γ) :
    Prod.snd '' T.coupons = range fun c => Arrow.mk (γ.coupon c) := by
  obtain ⟨P, rfl, hP⟩ := h
  obtain ⟨rfl, hP⟩ := Sigma.mk.inj hP
  obtain rfl := eq_of_heq hP
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨w, ⟨_, ⟨c, rfl⟩, hc, -⟩, rfl⟩
    exact ⟨c, hc.symm⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨(P.chart ∘ unitSquare.domRestrict (P.diagram.plaque c), _), ⟨_, ⟨c, rfl⟩, rfl,
      IsSameCoupon.refl _⟩, rfl⟩

/-- Value. The abstract graph has as many coupons as there are squares of coupons in `T`. -/
theorem ncard_coupons {T : InManifold C o} {γ : Γ.Colouring C} (h : IsEmbeddingOf T γ) :
    ((fun w => range w.1) '' T.coupons).ncard = Γ.coupons := by
  obtain ⟨P, rfl, hP⟩ := h
  obtain ⟨rfl, -⟩ := Sigma.mk.inj hP
  have h1 : (fun w : (unitSquare → M) × Arrow C => range w.1) '' P.graph.coupons =
      range fun c => P.chart '' (P.diagram.plaque c '' unitSquare) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨w, ⟨_, ⟨c, rfl⟩, -, hw⟩, rfl⟩
      refine ⟨c, (hw.range_eq.trans ?_).symm⟩
      rw [range_comp, range_domRestrict]
    · rintro _ ⟨c, rfl⟩
      refine ⟨(P.chart ∘ unitSquare.domRestrict (P.diagram.plaque c), _), ⟨_, ⟨c, rfl⟩, rfl,
        IsSameCoupon.refl _⟩, ?_⟩
      simp only [range_comp, range_domRestrict]
  rw [h1, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_fin]
  intro c c' (hc : P.chart '' (P.diagram.plaque c '' unitSquare) =
    P.chart '' (P.diagram.plaque c' '' unitSquare))
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, hqc⟩ : P.chart (P.diagram.plaque c (0, 0)) ∈
      P.chart '' (P.diagram.plaque c' '' unitSquare) :=
    hc ▸ mem_image_of_mem _ (mem_image_of_mem _ h0)
  have hs : ∀ (c : Fin P.diagram.graph.coupons) (q : ℝ × ℝ), q ∈ unitSquare →
      P.diagram.plaque c q ∈ P.nhd := fun c q hq =>
    P.support_subset_nhd (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))
  exact (P.diagram.plaque_injective c' c q (0, 0) hq h0
    (P.injOn_chart (hs c' q hq) (hs c _ h0) hqc)).1.symm

/-- Test. No base of a ribbon of the abstract graph is free. -/
theorem not_isFree {T : InManifold C o} {γ : Γ.Colouring C} (h : IsEmbeddingOf T γ)
    (b : Fin Γ.ribbons × Bool) : ¬ Γ.IsFree b := by
  obtain ⟨P, rfl, hP⟩ := h
  obtain ⟨rfl, -⟩ := Sigma.mk.inj hP
  intro hb
  obtain ⟨top, a, ha, -⟩ := P.diagram.free_end b hb
  cases top <;> simp [Boundary.empty] at ha

/-- Example. The theta graph, with two coupons joined by three ribbons, has an embedding into the
3-sphere for all directions and colours. -/
theorem exists_isEmbeddingOf_theta (ε : Fin 3 → Bool) (γ : (thetaGraph ε).Colouring C) :
    ∃ T : InManifold C (Manifold.sphereOrientation 3), IsEmbeddingOf T γ :=
  ⟨sphereGraph (Diagram.theta Boundary.empty_pts Boundary.empty_pts ε γ), sphereDrawing _, rfl, rfl⟩

/-- Example and non-example. An unknotted annulus of space of the colour `X` is an embedding of an
annulus exactly when that annulus has the colour `X`. -/
theorem isEmbeddingOf_loop_iff (X : C) (ε : Bool) (γ : (Diagram.loopGraph ε).Colouring C) :
    IsEmbeddingOf (presentedIn RibbonSkein.isOrientedCube_id
      (Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε)) γ ↔ γ.ribbon 0 = X := by
  have h0 := isEmbeddingOf_presentedIn RibbonSkein.isOrientedCube_id
    (Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, hr⟩ : γ.ribbon 0 ∈ range (Diagram.loop (A := Boundary.empty) (B := Boundary.empty)
        Boundary.empty_pts Boundary.empty_pts X ε).colouring.ribbon := by
      rw [← ribbon_colours h0, ribbon_colours h]
      exact mem_range_self 0
    exact hr.symm
  · obtain ⟨f, g⟩ := γ
    obtain rfl : f = fun _ => X := funext fun r => (congrArg f (Subsingleton.elim r 0)).trans h
    obtain rfl : g = fun c => c.elim0 := funext fun c => c.elim0
    exact h0

/-- Non-example. An unknotted annulus of space is not an embedding of a graph with a coupon. -/
theorem not_isEmbeddingOf_loop (X : C) (ε : Bool) (γ : Γ.Colouring C) (h : Γ.coupons ≠ 0) :
    ¬ IsEmbeddingOf (presentedIn RibbonSkein.isOrientedCube_id
      (Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε)) γ := fun h' =>
  h ((ncard_coupons h').symm.trans (ncard_coupons (isEmbeddingOf_presentedIn
    RibbonSkein.isOrientedCube_id (Diagram.loop Boundary.empty_pts Boundary.empty_pts X ε))))

end Published2.ColouredRibbonGraph.UnderlyingSanity
