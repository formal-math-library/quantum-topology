/-
A configuration and the symmetric splitting carried to one side.
-/
import Canon.Lemmas.Manifold3.StabilisationImage
import Canon.Trisection.Proofs.Standard.Start
import Canon.Trisection.Proofs.Standard.Symmetric

/-!
# Two stages of one side

By bends and flows the side of a configuration and the half of the model reach a common side.
There one stage keeps the values of the configuration and another has two systems in standard
position.

## Main results

* `HandleCalculus.IsLevelConfiguration.exists_jointStages`: the two stages.
* `HandleCalculus.Standard.Stage.isSmoothHandlebody_sides`: both sides of a stage are handlebodies.
-/

open Set Function Metric Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open Canon Manifold3

universe w v u

namespace Standard

/-- A smooth disc in a side is a continuous disc in the closed side. -/
theorem exists_disc_of_boundsSmoothDiscIn {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U S : Set X} (h : BoundsSmoothDiscIn U S) :
    ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) (closure U) ∧
      InjOn D (sphere 0 1) ∧ D '' sphere 0 1 = S := by
  obtain ⟨d, hd, -, hi, hr, hb⟩ := h
  refine ⟨d, hd.continuous.continuousOn, fun z hz => ?_, hi.mono sphere_subset_closedBall, hr⟩
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
  exact closure_mono hb (image_closure_subset_closure_image hd.continuous ⟨z, hz, rfl⟩)

/-- The two closed sides of a stage are smooth handlebodies of its genus. -/
theorem Stage.isSmoothHandlebody_sides {M : ClosedOrientedManifold 3} {m g : ℕ}
    (σ : Stage M m g) :
    IsSmoothHandlebody g (closure σ.side) ∧
      IsSmoothHandlebody g (closure (closure σ.side)ᶜ) := by
  obtain ⟨e, -, he⟩ := exists_move_of_isFlowMovable σ.movable
  have h := (Bridge.isSmoothHeegaardSplitting_node σ.node).image e
  rw [σ.node_genus, show e '' closure σ.node.middle.lowSide = closure σ.side from
      (e.toHomeomorph.image_closure _).trans (congrArg closure he),
    show e '' σ.node.middle.lowSideᶜ = σ.sideᶜ from
      (image_compl_eq e.bijective).trans (congrArg (fun s => sᶜ) he)] at h
  exact ⟨h.isSmoothHandlebody_fst, by
    rw [σ.isSideCollar.closure_compl_closure]; exact h.isSmoothHandlebody_snd⟩

/-- A lift keeps the further curves disjoint. -/
theorem Stage.pairwise_disjoint_of_liftsTo {M : ClosedOrientedManifold 3} {m g : ℕ}
    {σ : Stage M m g} {τ : Stage M m (g + 1)} (hl : σ.LiftsTo τ)
    (h : Pairwise fun i j => Disjoint (σ.curve i).range (σ.curve j).range) :
    Pairwise fun i j => Disjoint (τ.curve i).range (τ.curve j).range := by
  obtain ⟨f, O, hlift, hf⟩ := hl
  intro i j hij
  refine disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  rw [(hf i).2, (hf j).2] at ht
  exact disjoint_left.1 (h hij) (mem_range_self s)
    ⟨t, hlift.injOn ((hf j).1 (mem_range_self t)) ((hf i).1 (mem_range_self s)) ht⟩

end Standard

open Standard

namespace IsLevelConfiguration

variable {T : Trisection.Diagram} {Y : Canon.ClosedOrientedManifold 3}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier} {H : Fin 2 → Set Y.carrier}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]
  {A B B' : Type*} [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring B'] [HopfAlgebra k B'] [FiniteDimensional k B']
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] B' →ₗ[k] k} {R : B' →ₗ[k] A →ₗ[k] k}
  {ΛA : A} {ΛB : B} {ΛC : B'}

variable (C) in
/-- A configuration and the model reach a common side: there a stage keeps the values of the
configuration, that of the diagram times a power of the pairing, and another stage of the same
genus has systems in standard position. -/
theorem exists_jointStages [ConnectedSpace Y.carrier] (h : IsLevelConfiguration T Y c H)
    (hb : IsBracketInput P Q R ΛA ΛB ΛC) :
    ∃ (G : ℕ) (σ : Stage Y T.genus G) (ρ : Stage Y 0 G), T.genus ≤ G ∧ σ.side = ρ.side ∧
      σ.CarriesValues k C (kappaBand c) ∧
      (Pairwise fun i j => Disjoint (σ.curve i).range (σ.curve j).range) ∧
      IsPattern (T.k 0) ρ.left.curve ρ.right.curve ∧
      ∀ D : Trisection.Code T.genus, Trisection.IsCode T D →
        σ.HasValue P Q R ΛA ΛB ΛC
          (P ΛA ΛB ^ (G - T.genus) * D.stateSum P Q R ΛA ΛB ΛC) := by
  obtain ⟨φ⟩ := h.nonempty_diffeomorph
  obtain ⟨H₁, H₂, hsplit, hpat⟩ := exists_patternStage φ
  obtain ⟨W, W', hW, hW', hm⟩ :=
    PieceSplitting.exists_bends_of_splittings h.isSmoothHeegaardSplitting hsplit
  obtain ⟨σ₀, hside, hband, hval, hdisj⟩ := h.exists_stage P Q R ΛA ΛB ΛC
  obtain ⟨n, σ₁, rfl, hn, hcarry, hdis, hv⟩ := Stage.exists_of_bends
    (P := fun {g} (σ : Stage Y T.genus g) => T.genus ≤ g ∧ σ.CarriesValues k C (kappaBand c) ∧
      (Pairwise fun i j => Disjoint (σ.curve i).range (σ.curve j).range) ∧
      ∀ D : Trisection.Code T.genus, Trisection.IsCode T D →
        σ.HasValue P Q R ΛA ΛB ΛC
          (P ΛA ΛB ^ (g - T.genus) * D.stateSum P Q R ΛA ΛB ΛC))
    (fun {g} σ τ hl hσ => ⟨hσ.1.trans g.le_succ, Stage.carriesValues_of_liftsTo hl hσ.2.1,
      Stage.pairwise_disjoint_of_liftsTo hl hσ.2.2.1, fun D hD => by
        rw [Nat.succ_sub hσ.1, pow_succ', mul_assoc]
        exact (hσ.2.2.2 D hD).lift hb hl⟩)
    σ₀ ⟨le_rfl, fun W z => by rw [show σ₀.bands = kappaBand c from funext hband],
      hdisj, fun D hD => by
      rw [Nat.sub_self, pow_zero, one_mul]
      exact hval D hD⟩ (hside ▸ hW)
  obtain ⟨e, he, heV⟩ := exists_move_of_isFlowMovable hm
  obtain ⟨n', ρ, hρ, hp⟩ := hpat W' hW'
  set σ := σ₁.move e he heV hm
  obtain ⟨α, -⟩ := exists_levelDiffeomorph ρ.isSideCollar
    (hρ.symm ▸ σ.isSideCollar : IsSideCollar σ.collar ρ.side)
  have hgen : T.k 0 + n' = T.genus + n := genus_eq_of_cutVertex (ρ.left.map α) σ.left
  obtain ⟨ρ', hρ', hp'⟩ : ∃ ρ' : Stage Y 0 (T.genus + n), ρ'.side = W' ∧
      IsPattern (T.k 0) ρ'.left.curve ρ'.right.curve := hgen ▸ ⟨ρ, hρ, hp⟩
  exact ⟨_, σ, ρ', hn, hρ'.symm, Stage.carriesValues_move e he heV hm hcarry, hdis, hp',
    fun D hD => hv D hD⟩

end IsLevelConfiguration

end HandleCalculus

end
