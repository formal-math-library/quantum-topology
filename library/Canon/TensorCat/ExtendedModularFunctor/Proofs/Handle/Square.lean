/-
Squares of handle cobordisms and cylinders of compatible morphisms.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Regular
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Cylinder
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Square

/-!
# Handle cobordisms commute with compatible morphisms

Let morphisms of a surface to be glued and of the glued surface be compatible with two gluings
and have one weight.  Then the handle cobordisms of the gluings with one expression on the arc,
carrying the Lagrangian subspaces, make a commutative square with the cobordisms of the morphisms.

## Main results

* `BordismPresentation.ModularFunctor.IsHandle.isAdmissible`.
* `BordismPresentation.ModularFunctor.IsHandle.cylinderMor_square`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S S' T T' : ParametrizedSurface}

namespace SmoothModel

variable {X : SmoothModel S} {X' : SmoothModel S'} {σ : S.index ≃ S'.index}

/-- The marked points of a decorated model are the centres of the discs. -/
theorem image_pt_marks {C : Type u} (X : SmoothModel S) (l : S.index → C) :
    MarkedPoint.pt '' (X.decorate l).marks = range fun i => X.disc i 0 := by
  show MarkedPoint.pt '' range (fun i => X.mark i (l i)) = _
  rw [← range_comp]
  rfl

/-- A map of collared spaces which is the homeomorphism read in the models on the ends, and
respects the collars over small discs, matches the ends with every representative. -/
theorem Represents.isEndMatched {h : DiscHomeo σ}
    {d : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X'.surface.carrier} (hd : X.Represents X' h d)
    {W W' : Type*} {c : EuclideanHalfSpace 1 × X.surface.carrier → W}
        {c' : EuclideanHalfSpace 1 × X'.surface.carrier → W'}
    {g : W → W'}
    (h0 : ∀ x, g (c (halfLineMk 0, x)) = c' (halfLineMk 0, readHomeo X X' h x))
    {r δ : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) (hδ : 0 < δ)
    (hnear : ∀ i, ∀ z ∈ ball (0 : ℂ) r, ∀ t ∈ Ico 0 δ,
      g (c (halfLineMk t, X.disc i z)) = c' (halfLineMk t, X'.disc (σ i) z)) :
    IsEndMatched c c' g d (range fun i => X.disc i 0) := by
  obtain ⟨H, hb, hH0, hH1, hfix⟩ := hd
  refine ⟨H.comp ⟨fun p => (unitInterval.symm p.1, p.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩,
    interior {x | (∃ i, ∃ z ∈ ball (0 : ℂ) r, X.disc i z = x) ∧ ∀ t, H (t, x) = H (0, x)},
    δ, fun s => hb (unitInterval.symm s), fun x => ?_, fun x => ?_, isOpen_interior,
    ?_, fun s x hx => ?_, hδ, fun p hp hx => ?_⟩
  · show H (unitInterval.symm 0, x) = d x
    rw [unitInterval.symm_zero, hH1]
  · show g (c (halfLineMk 0, x)) = c' (halfLineMk 0, H (unitInterval.symm 1, x))
    rw [unitInterval.symm_one, hH0]
    exact h0 x
  · rintro _ ⟨i, rfl⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    obtain ⟨Φ, hΦ0, hΦ⟩ := X.smooth i 0 (mem_ball_self (by norm_num))
    have himg : Φ '' (Φ.source ∩ ball 0 r) ∈ 𝓝 (Φ 0) :=
      (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (Φ.open_source.inter isOpen_ball) inter_subset_left).mem_nhds
        ⟨0, ⟨hΦ0, mem_ball_self hr⟩, rfl⟩
    rw [← hΦ hΦ0] at himg
    filter_upwards [himg, hfix i] with x hx hx'
    obtain ⟨z, ⟨hzΦ, hz⟩, rfl⟩ := hx
    exact ⟨⟨i, z, hz, hΦ hzΦ⟩, hx'⟩
  · show H (unitInterval.symm s, x) = H (unitInterval.symm 1, x)
    rw [unitInterval.symm_one]
    exact (interior_subset hx).2 _
  · show g (c p) = c' (p.1, H (unitInterval.symm 1, p.2))
    obtain ⟨⟨i, z, hz, he⟩, -⟩ := interior_subset hx
    have hz' : z ∈ closedBall (0 : ℂ) 1 :=
      ball_subset_closedBall (ball_subset_ball (hr'.trans (by norm_num)) hz)
    rw [unitInterval.symm_one, hH0, ← he, X.read_disc X' h i hz']
    simpa only [halfLineMk_coord, he] using
      hnear i z hz (halfLineCoord p.1) ⟨halfLineCoord_nonneg _, hp⟩

end SmoothModel

variable {a b : S.index} {a' b' : S'.index} {G : Gluing S a b T} {G' : Gluing S' a' b' T'}
  {X : SmoothModel S} {X' : SmoothModel S'} {Y : SmoothModel T} {Y' : SmoothModel T'}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Handle cobordisms are admissible, every component meeting the incoming end. -/
theorem IsHandle.isAdmissible {lS : S.index → C} {l : T.index → C} {V V' : C}
    {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}
    {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)} (hW : IsHandle G X Y E W) :
    W.IsAdmissible := fun w hw => by
  obtain ⟨-, -, -, -, q, hq, -⟩ := hW
  obtain ⟨x, hx⟩ := hq.exists_inEnd_mem_connectedComponent w
  exact absurd hw (not_disjoint_iff.2 ⟨_, hx, x, rfl⟩)

/-- **Handle cobordisms commute with compatible morphisms.** -/
theorem IsHandle.cylinderMor_square {f : Morphism S S'} {g : Morphism T T'}
    {hf : S.surface.carrier ≃ₜ S'.surface.carrier} {hg : T.surface.carrier ≃ₜ T'.surface.carrier}
    (hfr : f.IsRepresentedBy hf) (hgr : g.IsRepresentedBy hg)
    (hbody : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x)) (ha : f.perm a = a')
    (hb : f.perm b = b') (hkeep : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (hweight : g.weight = f.weight) {lS' : S'.index → C} {l' : T'.index → C} {V V' : C}
    {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}
    {W : DecoratedCobordism (X.decorate fun i => lS' (f.perm i))
      (Y.decorate fun j => l' (g.perm j))}
    {W' : DecoratedCobordism (X'.decorate lS') (Y'.decorate l')} (hW : IsHandle G X Y E W)
    (hW' : IsHandle G' X' Y' E W') (hL : CarriesLagrangians W) (hL' : CarriesLagrangians W') :
    cylinderMor X X' f lS' ≫
        Cob.homMk (S := (⟨X'.decorate lS'⟩ : Cob (cobordismLaws C))) (T := ⟨Y'.decorate l'⟩) W'
          hW'.isAdmissible =
      Cob.homMk (S := (⟨X.decorate fun i => lS' (f.perm i)⟩ : Cob (cobordismLaws C)))
          (T := ⟨Y.decorate fun j => l' (g.perm j)⟩) W hW.isAdmissible ≫
        cylinderMor Y Y' g l' := by
  obtain ⟨hh, hhf⟩ := hfr
  obtain ⟨kh, khg⟩ := hgr
  obtain ⟨d, A, hd, hA⟩ := exists_cylinder_represents X X' ⟨hf, hh⟩ f.weight lS'
  obtain ⟨e, B, he, hB⟩ := exists_cylinder_represents Y Y' ⟨hg, kh⟩ g.weight l'
  rw [cylinderMor_eq_homMk f lS' hhf hd hA, cylinderMor_eq_homMk g l' khg he hB]
  have had := hW.isAdmissible
  have had' := hW'.isAdmissible
  obtain ⟨hV, hV', -, hw, q, hq, hfig⟩ := hW
  obtain ⟨-, -, -, hw', q', hq', hfig'⟩ := hW'
  obtain ⟨F, hF⟩ := hq.exists_homeomorph hq' ⟨hf, hh⟩ ha hb
  have hK : f.perm '' range G.keep = range G'.keep := by
    rw [← range_comp, show f.perm ∘ G.keep = G'.keep ∘ g.perm from funext hkeep,
      g.perm.surjective.range_comp]
  obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
  obtain ⟨δ', hδ', hin'⟩ := hq'.eq_inCollar
  obtain ⟨η, hη, hout⟩ := hq.eq_outCollar
  obtain ⟨η', hη', hout'⟩ := hq'.eq_outCollar
  have hm : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 4) → z ∈ closedBall (0 : ℂ) 1 := fun hz =>
    ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
  refine homMk_square_of_homeomorph had had' hL hL' hd.preserves (hd.image_marks lS')
    he.preserves (he.image_marks l') F ?_ ?_ ?_ ?_ ?_ hA hB ?_
  · rw [SmoothModel.image_pt_marks]
    refine hd.isEndMatched (hq.apply_inEnd hq' hF) hq.radius_pos hq.radius_le
      (lt_min (lt_min hδ hδ') one_pos) fun i z hz t ht => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ : (t < δ ∧ t < δ') ∧ t < 1 := by simpa [lt_min_iff] using ht.2
    rw [← hin i z hz t ⟨ht.1, h1⟩, hF _ t ⟨ht.1, h3.le⟩, readHomeo_disc _ i (hm hz),
      hin' _ z hz t ⟨ht.1, h2⟩]
  · rw [SmoothModel.image_pt_marks]
    refine he.isEndMatched (hq.apply_outEnd hq' (k := ⟨hg, kh⟩) hbody hkeep hF) hq.radius_pos
      hq.radius_le (lt_min (lt_min hη hη') one_pos) fun j z hz t ht => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ : (t < η ∧ t < η') ∧ t < 1 := by simpa [lt_min_iff] using ht.2
    rw [← hout j z hz t ⟨ht.1, h1⟩, hF _ (1 - t) ⟨by linarith, by linarith [ht.1]⟩,
      readHomeo_disc _ _ (hm hz)]
    show q' (X'.disc (f.perm (G.keep j)) z, 1 - t) = _
    rw [hkeep, hout' _ z hz t ⟨ht.1, h2⟩]
  · intro x hx hi
    rcases hx with (hx | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩
    · rw [CobordismGraph.iUnion_chart_image_support_eq, hfig] at hx
      exact hq.isLocalDiffeomorphAt_of_mem_figure hF hq' ha hb _ _ E hx
    all_goals
      refine absurd hi ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 ?_)
      show _ ∈ (𝓡∂ (2 + 1)).boundary W.toBordismB.carrier
      rw [← W.toBordismB.range_boundaryMap]
      simp [BordismB.boundaryMap, BordismB.inEnd, BordismB.outEnd]
  · rw [hfig, hfig']
    exact hq.map_handleFigure hF hq' ha hb hK (fun _ => rfl) hV hV' E
  · intro w hw
    obtain ⟨x, hx⟩ := hq.exists_inEnd_mem_connectedComponent w
    exact disjoint_left.1 hw hx (Or.inl ⟨x, rfl⟩)
  · rw [hw, hw', hweight]; ring

end BordismPresentation.ModularFunctor

end
