/-
Tests for framings of the flow category of a diagram on the cube.
-/
import Canon.Lemmas.Burnside.CubeArrowFunctor
import Canon.Lemmas.Burnside.PointFunctor
import Canon.Lemmas.Burnside.RealizationOneCohomology
import Canon.Lemmas.Khovanov.SpectrumCohomologyVertex
import Canon.Lemmas.StatementNotions.KhovanovFlow.Cochains
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Realization
import Canon.Lemmas.StatementNotions.KhovanovFlow.Isotopy
import Canon.Lemmas.StatementNotions.KhovanovFlow.Parts
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.Refinement
import Canon.Lemmas.StatementNotions.KhovanovFlow.Spectrum
import Canon.Lemmas.StatementNotions.KhovanovFlow.Values
import Canon.StatementNotions.FlowCategory.Sanity
import Canon.StatementNotions.FlowFraming
import Canon.StatementNotions.FlowRealization.Sanity

/-!
# Tests for framings of the flow category of a diagram on the cube

Every diagram on the cube has a cubical neat embedding, which gives a realisation without any
perturbation. Any two realisations are stably homotopy equivalent, and so is the realisation of a
spatial refinement of the diagram. If there are no morphisms between two parts of the flow category,
then a realisation is the wedge of realisations of the parts. The reduced cohomology of a
realisation is that of the cochains of the diagram; for a link diagram it is Khovanov homology. If
the diagram has elements at one vertex only, then the realisations are wedges of spheres, and if it
has one element at each end of an edge, then they are Moore spectra.
-/

namespace StatementNotions.FlowFramingSanity

universe u

open CategoryTheory Finset FlowCategory

variable {n N b : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- **The flow category of every diagram on the cube has a realisation.** -/
theorem exists_isFlowRealization
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}) :
    ∃ X, IsFlowRealization F X :=
  KhovanovFlow.exists_isFlowRealization F

/-- **Framed flow categories and little boxes give the same spectrum**: a realisation is stably
homotopy equivalent to the realisation of every spatial refinement of the diagram. -/
theorem stablyEquivalent_realization {X : Topology.FormalSuspension.{u}}
    (h : IsFlowRealization F X) {k : ℕ} (R : Burnside.SpatialRefinement F k) :
    X.StablyEquivalent R.realization :=
  h.stablyEquivalent_realization R

/-- **The choices do not matter**: two realisations are stably homotopy equivalent. -/
theorem stablyEquivalent {X X' : Topology.FormalSuspension.{u}} (h : IsFlowRealization F X)
    (h' : IsFlowRealization F X') : X.StablyEquivalent X' := by
  obtain ⟨R⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube n) F _ le_rfl
  exact (stablyEquivalent_realization h R).trans (stablyEquivalent_realization h' R).symm

/-- **A realisation is a wedge**: if there are no morphisms between objects of different classes,
then it is the wedge of realisations of the diagrams that belong to the classes. -/
theorem exists_isColimit {I : Type*} {c : FlowCategory F → I}
    (hc : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → c x = c y) {X : Topology.FormalSuspension.{u}}
    (h : IsFlowRealization F X) : ∃ (Y : I → PointedTopCat.{u}) (f : ∀ i, Y i ⟶ X.space),
      (∀ i, IsFlowRealization (part hc i) ⟨Y i, X.degree⟩) ∧
        Nonempty (Limits.IsColimit (Limits.Cofan.mk X.space f)) :=
  h.exists_isColimit hc

section Cubical

variable {δ T : ℝ} {ι₀ : PointMap (pointDiagram.{u} n) d} {φ₀ : FrameMap (pointDiagram.{u} n) d}
  {ι : PointMap F d} {φ : FrameMap F d}

/-- **The flow category of every diagram on the cube has a cubical neat embedding** over a framed
neat embedding of the cube flow category. -/
theorem exists_isCubicalEmbedding
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}) :
    ∃ (d : Fin n → ℕ) (ι₀ : PointMap (pointDiagram.{u} n) d) (φ₀ : FrameMap (pointDiagram.{u} n) d)
      (δ T : ℝ) (ι : PointMap F d) (φ : FrameMap F d),
      IsFramedFamily 0 (fun _ => ι₀) (fun _ => φ₀) ∧ IsThickening 0 ι₀ φ₀ δ T ∧
        IsFramedFamily 0 (fun _ => ι) (fun _ => φ) ∧ IsCubicalEmbedding 0 δ ι₀ φ₀ ι φ :=
  KhovanovFlow.exists_isCubicalEmbedding F

/-- **An isotopy does not change the homotopy type**: the spaces of the framed neat embeddings at
its two ends are homotopy equivalent, whatever the sizes of their cells are. -/
theorem nonempty_basedHomotopyEquiv_of_isIsotopy {ι : unitInterval → PointMap F d}
    {φ : unitInterval → FrameMap F d} (h : IsIsotopy b ι φ) (hN : b + n ≤ N) {r R r' R' : ℝ}
    (h₀ : IsThickening b (ι 0) (φ 0) r R) (h₁ : IsThickening b (ι 1) (φ 1) r' R') :
    Nonempty (ContinuousMap.BasedHomotopyEquiv (flowRealization (level b) (ι 0) (φ 0) r R).pt
      (flowRealization (level b) (ι 1) (φ 1) r' R').pt) :=
  h.nonempty_basedHomotopyEquiv hN h₀ h₁

/-- **Every realisation is the space of a cubical neat embedding, up to homotopy.** -/
theorem exists_basedHomotopyEquiv {X : Topology.FormalSuspension.{u}} (h : IsFlowRealization F X) :
    ∃ (N b : ℕ) (d : Fin N → ℕ) (ι₀ : PointMap (pointDiagram.{u} n) d)
      (φ₀ : FrameMap (pointDiagram.{u} n) d) (δ T : ℝ) (ι : PointMap F d) (φ : FrameMap F d)
      (r R : ℝ), IsFramedFamily b (fun _ => ι₀) (fun _ => φ₀) ∧ IsThickening b ι₀ φ₀ δ T ∧
        IsFramedFamily b (fun _ => ι) (fun _ => φ) ∧ IsCubicalEmbedding b δ ι₀ φ₀ ι φ ∧
        IsThickening b ι φ r R ∧ X.degree = -(b + ∑ i, d i : ℤ) ∧
        Nonempty (ContinuousMap.BasedHomotopyEquiv X.space.pt
          (flowRealization (level b) ι φ r R).pt) := by
  obtain ⟨N, b, d, ι₀, φ₀, δ, T, ι, φ, r, R, hN, h₀, hT, h, hι, hR, rfl⟩ := h
  obtain ⟨r', R', hR'⟩ := (h.1.const 0).exists_isThickening hN (h.2 0)
  exact ⟨N, b, d, ι₀, φ₀, δ, T, ι 0, φ 0, r', R', h₀, hT, h.1.const 0, hι, hR', rfl,
    ContinuousMap.nonempty_basedHomotopyEquiv_symm (h.nonempty_basedHomotopyEquiv hN hR' hR)⟩

/-- **A cubical neat embedding gives a realisation**, without any perturbation. Its points lie in
the box of the embedding of the cube flow category. -/
theorem isFlowRealization_of_isCubicalEmbedding {r R : ℝ} (hN : b + n ≤ N)
    (h₀ : IsFramedFamily b (fun _ => ι₀) fun _ => φ₀) (hT : IsThickening b ι₀ φ₀ δ T)
    (h : IsFramedFamily b (fun _ => ι) fun _ => φ) (hι : IsCubicalEmbedding b δ ι₀ φ₀ ι φ)
    (hR : IsThickening b ι φ r R) :
    IsFlowRealization F ⟨flowRealization (level b) ι φ r R, -(b + ∑ i, d i : ℤ)⟩ ∧
      ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y), y.level b < x.level b → ∀ κ, |ι f κ| < T := by
  refine ⟨⟨N, b, d, ι₀, φ₀, δ, T, fun _ => ι, fun _ => φ, r, R, hN, h₀, hT, ⟨h, fun _ => hι.1⟩, hι,
    hR, rfl⟩, fun x y f hxy κ => ?_⟩
  obtain ⟨-, c, hc, hf⟩ := hι.2 f
  rw [hf]
  exact (hT.2.2 _ c hxy fun k => (hc k).le).1 κ

/-- Morphisms over one morphism of the cube flow category have the same vectors. -/
theorem frame_eq_of_isCubicalEmbedding (h : IsCubicalEmbedding b δ ι₀ φ₀ ι φ)
    {x y : FlowCategory F} {f f' : x ⟶ y} (hf : f.2 = f'.2) : φ f = φ f' := by
  have h₁ : (cubicalFlowCategory F).map x y f = (cubicalFlowCategory F).map x y f' :=
    Prod.ext (Subsingleton.elim _ _) hf
  rw [(h.2 f).1, (h.2 f').1, h₁]

/-- **A perturbation of the framing that is pulled back from the cube** gives the same spectrum: let
a smooth family of framed neat immersions lead from the composite of a framed neat embedding of the
cube flow category with the projection to a framed neat embedding. Its space is stably homotopy
equivalent to every realisation. -/
theorem stablyEquivalent_of_pullback {ι : unitInterval → PointMap F d}
    {φ : unitInterval → FrameMap F d} {r R : ℝ} {X : Topology.FormalSuspension.{u}}
    (hX : IsFlowRealization F X) (hN : b + n ≤ N)
    (h₀ : IsFramedFamily b (fun _ => ι₀) fun _ => φ₀) (hι₀ : IsEmbedding b ι₀)
    (h : IsFramedFamily b ι φ) (h0 : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y),
      ι 0 f = ι₀ ((cubicalFlowCategory F).map x y f) ∧
        φ 0 f = φ₀ ((cubicalFlowCategory F).map x y f)) (hR : IsThickening b (ι 1) (φ 1) r R) :
    X.StablyEquivalent ⟨flowRealization (level b) (ι 1) (φ 1) r R, -(b + ∑ i, d i : ℤ)⟩ := by
  obtain ⟨δ, T, hT⟩ := h₀.exists_isThickening hN hι₀
  obtain ⟨T₀, -, -⟩ := (h₀.isThickening_iff hN 0).1 hT
  obtain ⟨T₁, rfl, rfl⟩ := (h.isThickening_iff hN 1).1 hR
  obtain ⟨S⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube n) F _ le_rfl
  exact (stablyEquivalent_realization hX S).trans (KhovanovFlow.stablyEquivalent_of_family
    ((Nat.le_add_right b n).trans hN) (h₀.isTransverseFamily hN) T₀
    ((h.isTransverseFamily hN).isTubular fun _ _ f => level_eq_add_card f)
    (FlowFraming.eq_of_forall (fun _ _ f => (h0 f).1) fun _ _ f => (h0 f).2) rfl T₁ S).symm

end Cubical

/-- **The morphisms over an edge of the cube are the elements of the correspondence**: the space of
morphisms from `x` to `y` has one point for every element with the source `x` and the target `y`. -/
theorem card_hom_of_edge {x y : FlowCategory F} (f : x.vertex ⟶ y.vertex) {i : Fin n}
    (hi : dropped x.vertex y.vertex = {i}) : Nat.card (x ⟶ y) =
      Nat.card {a : (F.map f.toLoc).carrier //
        (F.map f.toLoc).source a = x.element ∧ (F.map f.toLoc).target a = y.element} := by
  obtain ⟨q⟩ : Nonempty (permutohedron (dropped x.vertex y.vertex)) := by
    rw [hi]
    refine ⟨Pi.single i 1, fun j hj => Pi.single_eq_of_ne (notMem_singleton.1 hj) 1, by simp,
      fun T hT => ?_⟩
    rcases subset_singleton_iff.1 hT with rfl | rfl <;> simp
  have hq (p : permutohedron (dropped x.vertex y.vertex)) : p = q := by
    refine Subtype.ext (funext fun j => ?_)
    by_cases hj : j = i
    · rw [hj, FlowCategorySanity.apply_eq_one p.2 hi, FlowCategorySanity.apply_eq_one q.2 hi]
    · have hj' : j ∉ dropped x.vertex y.vertex := by rwa [hi, notMem_singleton]
      rw [p.2.1 j hj', q.2.1 j hj']
  obtain ⟨⟨f⟩⟩ := f
  exact Nat.card_congr
    { toFun := fun p => p.1.2
      invFun := fun a => (⟨⟨⟨f⟩⟩, a⟩, q)
      left_inv := fun p => Prod.ext rfl (hq p.2).symm
      right_inv := fun _ => rfl }

/-- An embedding is injective on every space of morphisms between objects of different levels. -/
theorem injective_of_isEmbedding {ι : PointMap F d} (h : IsEmbedding b ι) {x y : FlowCategory F}
    (hxy : y.level b < x.level b) : Function.Injective fun f : x ⟶ y => ι f := fun f f' hf =>
  eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (h f f' rfl rfl hxy hf)).2)).2

/-- **An isotopy from a cubical neat embedding gives a realisation**, and points on a line do not
change places along it: let `x` be of the level `i + 1` and `y` of the level `i`, and let `dᵢ = 1`,
so that the points of the morphisms from `x` to `y` lie on a line. Then their order at the end of
the isotopy is that at its beginning. -/
theorem isFlowRealization_of_isIsotopy {δ T r R : ℝ} {ι₀ : PointMap (pointDiagram.{u} n) d}
    {φ₀ : FrameMap (pointDiagram.{u} n) d} {ι : unitInterval → PointMap F d}
    {φ : unitInterval → FrameMap F d} (hN : b + n ≤ N)
    (h₀ : IsFramedFamily b (fun _ => ι₀) fun _ => φ₀) (hT : IsThickening b ι₀ φ₀ δ T)
    (h : IsIsotopy b ι φ) (hι : IsCubicalEmbedding b δ ι₀ φ₀ (ι 0) (φ 0))
    (hR : IsThickening b (ι 1) (φ 1) r R) :
    IsFlowRealization F ⟨flowRealization (level b) (ι 1) (φ 1) r R, -(b + ∑ i, d i : ℤ)⟩ ∧
      ∀ (k : Σ i : Fin N, Fin (d i)) ⦃x y : FlowCategory F⦄ (f f' : x ⟶ y), d k.1 = 1 →
        x.level b = k.1 + 1 → y.level b = k.1 → ι 0 f (.inr k) < ι 0 f' (.inr k) →
          ι 1 f (.inr k) < ι 1 f' (.inr k) := by
  refine ⟨⟨N, b, d, ι₀, φ₀, δ, T, ι, φ, r, R, hN, h₀, hT, h, hι, hR, rfl⟩,
    fun k x y f f' hk hx hy h0 => ?_⟩
  have hc (f : x ⟶ y) : Continuous fun t => ι t f (.inr k) := by
    obtain ⟨U, v, w, hU, hv, -, h₁⟩ := h.1.2 f.1
    refine (EuclideanSpace.proj (.inr k)).continuous.comp
      ((hv.continuousOn.comp_continuous (f := fun t : unitInterval => ((t : ℝ), (f.2 : Fin n → ℝ)))
        (by fun_prop) fun t => (h₁ t f.2).1).congr fun t => (h₁ t f.2).2.1)
  by_contra h1
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge ((hc f').sub (hc f))
    ⟨1, sub_nonpos.2 (not_lt.1 h1)⟩ ⟨0, (sub_pos.2 h0).le⟩
  have hf : ι t f = ι t f' := by
    have h₁ := (h.1.1 t f).1
    have h₂ := (h.1.1 t f').1
    rw [hx, hy] at h₁ h₂
    ext κ
    rcases κ with i | ⟨i, j⟩
    · rw [h₁.1 i (by omega), h₂.1 i (by omega)]
    by_cases hi : i = k.1
    · subst hi
      have : Subsingleton (Fin (d k.1)) := Fin.subsingleton_iff_le_one.2 hk.le
      rw [Subsingleton.elim j k.2]
      exact (sub_eq_zero.1 ht).symm
    · have hi' : (i : ℕ) ≠ k.1 := fun h => hi (Fin.ext h)
      rw [h₁.2 ⟨i, j⟩ (by dsimp only; omega), h₂.2 ⟨i, j⟩ (by dsimp only; omega)]
  have := injective_of_isEmbedding (h.2 t) (by omega) hf
  exact h0.ne (by rw [this])

/-- A thickening is a thickening of an embedding. -/
theorem isEmbedding_of_isThickening {ι : PointMap F d} {φ : FrameMap F d} {r R : ℝ}
    (h : IsThickening b ι φ r R) : IsEmbedding b ι := fun x y x' y' f f' hx hy hxy hf =>
  have h₀ : ∀ k : Σ i : Fin N, Fin (d i), |(0 : (Σ i : Fin N, Fin (d i)) → ℝ) k| ≤ r :=
    fun _ => (abs_zero (α := ℝ)).trans_le h.1.le
  ((h.2.2 f 0 hxy h₀).2.2.2 f' 0 hx hy h₀ (by simp [flowTube, hf])).1

/-- The cells are convex. -/
theorem convex_cell (d : Fin N → ℕ) (r R : ℝ) (m : ℕ) : Convex ℝ (FlowSpace.cell d r R m) := by
  intro v hv w hw s t hs ht hst i
  refine ⟨?_, fun k => ?_⟩
  · have h₁ := (hv i).1
    have h₂ := (hw i).1
    change if _ then 0 ≤ s * v _ + t * w _ ∧ s * v _ + t * w _ ≤ R else s * v _ + t * w _ = 0
    split_ifs at h₁ h₂ ⊢ with hi
    · exact convex_Icc (0 : ℝ) R h₁ h₂ hs ht hst
    · rw [h₁, h₂, mul_zero, mul_zero, add_zero]
  · exact abs_le.2 (convex_Icc (-(if i < m then R else r)) (if i < m then R else r)
      (abs_le.1 ((hv i).2 k)) (abs_le.1 ((hw i).2 k)) hs ht hst)

/-- The space of a framed flow category is connected if every cell has a point that is sent to the
base point. -/
theorem connectedSpace_of_forall_exists {C : Type u} [Category.{u} C] {g : C → ℕ}
    {ι : ∀ ⦃x y : C⦄, (x ⟶ y) → FlowSpace d}
    {φ : ∀ ⦃x y : C⦄, (x ⟶ y) → (Σ i : Fin N, Fin (d i)) → FlowSpace d} {r R : ℝ}
    (h : ∀ x, ∃ a, flowPoint g ι φ r R x a = (flowRealization g ι φ r R).pt) :
    ConnectedSpace (flowRealization g ι φ r R).right := by
  have hp : IsPreconnected (Set.univ : Set (flowRealization g ι φ r R).right) := by
    refine isPreconnected_of_forall (flowRealization g ι φ r R).pt fun p _ => ?_
    obtain ⟨⟨⟨⟩⟩ | ⟨x, a⟩, rfl⟩ := Quot.exists_rep p
    · exact ⟨{_}, Set.subset_univ _, rfl, rfl, isPreconnected_singleton⟩
    · have := isPreconnected_iff_preconnectedSpace.1 (convex_cell d r R (g x)).isPreconnected
      exact ⟨Set.range (flowPoint g ι φ r R x), Set.subset_univ _, h x, ⟨a, rfl⟩,
        isPreconnected_range (continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk))⟩
  exact { isPreconnected_univ := hp, toNonempty := ⟨(flowRealization g ι φ r R).pt⟩ }

/-- **Every object over a vertex that is not the lowest one gives a cell of positive dimension**: if
the set at the lowest vertex is empty, then a realisation is connected. -/
theorem connectedSpace_of_isEmpty {X : Topology.FormalSuspension.{u}} (h : IsFlowRealization F X)
    (hF : IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier) : ConnectedSpace X.space.right := by
  obtain ⟨N, b, d, ι₀, φ₀, δ, T, ι, φ, r, R, hN, -, -, ⟨hc, -⟩, -, ⟨hr, hR, ht⟩, rfl⟩ := h
  have key (x : FlowCategory F) : ∃ a : FlowSpace.cell d r R (x.level b),
      flowPoint (level b) (ι 1) (φ 1) r R x a =
        (flowRealization (level b) (ι 1) (φ 1) r R).pt := by
    have hx : 0 < x.vertex.weight := by
      rw [Burnside.Cube.weight, card_pos]
      by_contra hx
      obtain ⟨⟨v⟩, a⟩ := x
      have hv : v = fun _ => false := funext fun j => by
        by_contra hj
        exact hx ⟨j, by simpa using hj⟩
      subst hv
      exact hF.false a
    have hx' : x.level b ≤ N := (Nat.add_le_add_left x.vertex.weight_le b).trans hN
    obtain ⟨i, hi⟩ : ∃ i : Fin N, (i : ℕ) + 1 = x.level b :=
      ⟨⟨x.level b - 1, by unfold level at *; omega⟩, by unfold level; dsimp only; omega⟩
    have ha : EuclideanSpace.single (.inl i) R ∈ FlowSpace.cell d r R (x.level b) := fun j => by
      refine ⟨?_, fun k => ?_⟩
      · rw [PiLp.single_apply]
        by_cases hj : j = i
        · rw [hj, if_pos (by omega), if_pos rfl]
          exact ⟨hR.le, le_rfl⟩
        · rw [if_neg fun h => hj (Sum.inl.inj h)]
          split_ifs
          · exact ⟨le_rfl, hR.le⟩
          · rfl
      · rw [PiLp.single_apply, if_neg Sum.inr_ne_inl, abs_zero]
        split_ifs
        exacts [hR.le, hr.le]
    refine ⟨⟨_, ha⟩, Quot.sound (.inr ⟨x, ⟨_, ha⟩, fun h => ?_, fun y c h => ?_, rfl, rfl⟩)⟩
    · have h₁ := (h i).1
      rw [if_pos (by omega), PiLp.single_apply, if_pos rfl] at h₁
      exact h₁.2.false
    · obtain ⟨hyx, f, hf⟩ := h
      have h₁ := hf (.inl i)
      rw [PiLp.single_apply, if_pos rfl, if_pos ⟨Nat.le_of_lt_succ (hyx.trans_eq hi.symm),
        Nat.lt_of_succ_le hi.le⟩] at h₁
      have h₂ : flowTube (ι 1) (φ 1) f (fun k => c.1 (.inr k)) =
          flowTube (ι 1) (φ 1) f fun k => if |c.1 (.inr k)| ≤ r then c.1 (.inr k) else 0 := by
        refine congrArg (ι 1 f + ·) (sum_congr rfl fun k _ => ?_)
        dsimp only
        split_ifs with hk
        · rfl
        · rw [((hc.1 1) f).2.2.1 k fun h => hk (((c.2 k.1).2 k.2).trans_eq (if_neg h.1.not_gt)),
            smul_zero, smul_zero]
      have h₃ := (ht f (fun k => if |c.1 (.inr k)| ≤ r then c.1 (.inr k) else 0) hyx fun k => by
        split_ifs with hk
        exacts [hk, abs_zero.trans_le hr.le]).1 (.inl i)
      rw [← h₂, ← h₁, abs_of_pos hR] at h₃
      exact h₃.false
  exact connectedSpace_of_forall_exists key

/-- **A realisation of the constant diagram on the cube of dimension zero is a sphere of dimension
zero.**  It is a desuspension of a sphere, and the sphere is connected unless it is not desuspended
at all. -/
theorem connectedSpace_iff {X : Topology.FormalSuspension.{0}}
    (h : IsFlowRealization (pointDiagram.{0} 0) X) :
    ConnectedSpace X.space.right ↔ X.degree ≠ 0 := by
  obtain ⟨N, b, d, ι₀, φ₀, δ, T, ι, φ, r, R, hN, -, -, -, -, ⟨hr, hR, -⟩, rfl⟩ := h
  have hx (x : CubeFlowCategory 0) : x.level b = b :=
    (congrArg (b + ·) (Nat.le_zero.1 x.vertex.weight_le)).trans (add_zero b)
  change _ ↔ -(b + (∑ i, d i : ℕ) : ℤ) ≠ 0
  constructor
  · intro h h0
    have hb : b = 0 := by omega
    have hd (i : Fin N) (k : Fin (d i)) : False :=
      (finCongr (sum_eq_zero_iff.1 (by omega : ∑ i, d i = 0) i (mem_univ i)) k).elim0
    have hi (x : CubeFlowCategory 0) (i : Fin N) : ¬ (i : ℕ) < x.level b := by
      rw [hx, hb]
      exact Nat.not_lt_zero _
    let q : (flowRealization (level b) (ι 1) (φ 1) r R).right → Bool :=
      Quot.lift (Sum.elim (fun _ => false) fun _ => true) (by
        rintro _ _ (⟨x, y, a, c, -, rfl, rfl⟩ | ⟨x, a, ha, -⟩)
        · rfl
        · exact absurd (fun i => ⟨by simpa only [if_neg (hi x i)] using (a.2 i).1,
            fun k => (hd i k).elim⟩) ha)
    have hq : Continuous q :=
      continuous_quot_lift _ (continuous_const.sumElim continuous_const)
    obtain ⟨x⟩ : Nonempty (CubeFlowCategory 0) := ⟨⟨⟨Fin.elim0⟩, PUnit.unit⟩⟩
    have h₁ := h.toPreconnectedSpace.constant hq (x := Quot.mk _ (.inl PUnit.unit))
      (y := Quot.mk _ (.inr ⟨x, 0, fun i => ⟨by rw [if_neg (hi x i)]; rfl,
        fun k => (hd i k).elim⟩⟩))
    exact Bool.noConfusion h₁
  · intro h
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ FlowSpace.cell d r R b, v ∉ FlowSpace.interior d r R b := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, d i ≠ 0)
        refine ⟨EuclideanSpace.single (.inr ⟨i, ⟨0, Nat.pos_of_ne_zero hi⟩⟩) r, fun j => ?_,
          fun h => ?_⟩
        · simp only [if_neg (Nat.not_lt_zero _), PiLp.single_apply, if_neg Sum.inl_ne_inr,
            true_and]
          intro k
          split_ifs
          exacts [(abs_of_pos hr).le, abs_zero.trans_le hr.le]
        · have h₁ := (h i).2 ⟨0, Nat.pos_of_ne_zero hi⟩
          rw [if_neg (Nat.not_lt_zero _), PiLp.single_apply, if_pos rfl, abs_of_pos hr] at h₁
          exact h₁.false
      · refine ⟨EuclideanSpace.single (.inl ⟨b - 1, by omega⟩) R, fun j => ⟨?_, fun k => ?_⟩,
          fun h => ?_⟩
        · rw [PiLp.single_apply]
          split_ifs with h₁ h₂ h₂
          · exact ⟨hR.le, le_rfl⟩
          · exact ⟨le_rfl, hR.le⟩
          · cases h₂
            exact absurd (Nat.sub_one_lt_of_lt hb) h₁
          · rfl
        · rw [PiLp.single_apply, if_neg Sum.inr_ne_inl, abs_zero]
          split_ifs
          exacts [hR.le, hr.le]
        · have h₁ := (h ⟨b - 1, by omega⟩).1
          rw [if_pos (Nat.sub_one_lt_of_lt hb), PiLp.single_apply, if_pos rfl] at h₁
          exact h₁.2.false
    refine connectedSpace_of_forall_exists fun x => ?_
    rw [← hx x] at hv hv'
    exact ⟨⟨v, hv⟩, Quot.sound (.inr ⟨x, _, hv', fun y c h => by
      have h₁ := h.1
      rw [hx, hx] at h₁
      exact h₁.false, rfl, rfl⟩)⟩

/-- A point is not a realisation of the constant diagram on the cube of dimension zero. -/
theorem not_isFlowRealization_point :
    ¬ IsFlowRealization (pointDiagram.{0} 0) ⟨PointedTopCat.of PUnit.{1} PUnit.unit, 0⟩ :=
  fun h => (connectedSpace_iff h).1 (inferInstanceAs (ConnectedSpace PUnit)) rfl

section Values

open Burnside Topology

attribute [local instance] SpatialRefinement.compactSpace_wedge

/-- **Elements at one vertex only**: if the sets of a diagram are empty at all vertices but one,
with `i` ones, then a realisation is a wedge of spheres of dimension `i + k`, one for every element
at this vertex, desuspended `k` times. -/
theorem exists_homeomorph_wedge {X : FormalSuspension.{u}} (h : IsFlowRealization F X) (v : Cube n)
    (hF : ∀ w ≠ v, IsEmpty (F.obj ⟨w⟩).carrier) :
    ∃ (k : ℕ) (e : BoxMap.Wedge (F.obj ⟨v⟩).carrier (v.weight + k) ≃ₜ X.space.right),
      X.degree = -k ∧ e BoxMap.Wedge.base = X.space.pt := by
  obtain ⟨N, b, d, ι₀, φ₀, δ, r₀, ι, φ, s, r, hN, h₀, hι₀, h, h0, hT, rfl⟩ := h
  obtain ⟨T, rfl, rfl⟩ := (h.isThickening_iff hN 1).1 hT
  have hv : ∀ x : FlowCategory F, x.vertex = v := fun x =>
    by_contra fun hx => (hF _ hx).elim x.element
  have hX := KhovanovFlow.isCellular_realization T
  obtain ⟨e, he⟩ : ∃ e : (Fin (v.weight + (b + ∑ i, d i)) → unitInterval) ≃ₜ
      T.cell (b + v.weight), ∀ s, (e s).1 ∈ T.interior (b + v.weight) ↔ ∀ i, s i ≠ 0 ∧ s i ≠ 1 := by
    rw [← add_assoc, add_comm v.weight b]
    exact FlowRealizationSanity.exists_homeomorph_cell d T.radius_pos T.bound_pos
      ((Nat.add_le_add_left v.weight_le b).trans hN)
  have hb : ∀ a s, (∃ i, s i = 0 ∨ s i = 1) → T.point (mk v a) (e s) = T.realization.pt := by
    intro a s hs
    refine (hX.boundary (mk v a) (e s) fun h1 => ?_).resolve_right ?_
    · obtain ⟨i, hi⟩ := hs
      exact hi.elim ((he s).1 h1 i).1 ((he s).1 h1 i).2
    · rintro ⟨y, hy, -⟩
      rw [level, level, hv y] at hy
      exact lt_irrefl _ hy
  have hpt : ∀ c, BoxMap.Wedge.Collapsed c → Sum.elim (fun q : Σ _ : (F.obj ⟨v⟩).carrier, _ =>
      T.point (mk v q.1) (e q.2)) (fun _ => T.realization.pt) c = T.realization.pt := by
    rintro (q | _) hc
    · exact hb q.1 q.2 hc
    · rfl
  let f : BoxMap.Wedge (F.obj ⟨v⟩).carrier (v.weight + (b + ∑ i, d i)) → T.realization.right :=
    Quot.lift _ fun c c' h => (hpt c h.1).trans (hpt c' h.2).symm
  have hf : Continuous f := continuous_quot_lift _ (continuous_sum_dom.2
    ⟨continuous_sigma fun a => (hX.continuous (mk v a)).comp e.continuous, continuous_const⟩)
  have hint : ∀ a s, BoxMap.Wedge.mk a s ≠ .base → e s ∉ KhovanovFlow.cellBoundary T (mk v a) :=
    fun a s hs h => h ((he s).2 fun i => not_or.1 fun hi =>
      hs ((BoxMap.Wedge.mk_eq_base_iff a s).2 ⟨i, hi⟩))
  have hbase : ∀ z, f z = T.realization.pt → z = .base := fun z hz => by
    obtain rfl | ⟨a, s, rfl⟩ := z.eq_base_or_eq_mk
    · rfl
    · exact by_contra fun h => hX.ne_pt _ _ (hint a s h) hz
  have hbij : Function.Bijective f := by
    refine ⟨fun z z' h => ?_, fun p => ?_⟩
    · by_cases hz : f z = T.realization.pt
      · rw [hbase z hz, hbase z' (h ▸ hz)]
      have hz' : f z' ≠ T.realization.pt := h ▸ hz
      obtain ⟨a, s, rfl⟩ := z.eq_base_or_eq_mk.resolve_left fun h => hz (congrArg f h)
      obtain ⟨a', s', rfl⟩ := z'.eq_base_or_eq_mk.resolve_left fun h => hz' (congrArg f h)
      have h1 := hX.sigma_eq _ _ _ (hint a s fun h => hz (congrArg f h)) _
        (hint a' s' fun h => hz' (congrArg f h)) h
      obtain rfl : a = a' := eq_of_heq (Sigma.mk.inj (Sigma.mk.inj h1).1).2
      rw [e.injective (eq_of_heq (Sigma.mk.inj h1).2)]
    · by_cases hp : p = T.realization.pt
      · exact ⟨.base, hp.symm⟩
      obtain ⟨⟨w, a⟩, c, -, rfl⟩ := hX.exists_eq p hp
      obtain rfl : w = v := hv ⟨w, a⟩
      exact ⟨.mk a (e.symm c), congrArg (T.point (mk w a)) (e.apply_symm_apply c)⟩
  let e' : BoxMap.Wedge (F.obj ⟨v⟩).carrier (v.weight + (b + ∑ i, d i)) ≃ₜ T.realization.right :=
    hf.homeoOfEquivCompactToT2 (f := .ofBijective f hbij)
  exact ⟨_, e', by push_cast; rfl, rfl⟩

/-- **The cells form the cochain complex of the diagram**: the reduced cohomology of a realisation
is zero in negative degrees, and in degree `m` it is the cohomology of the cochains of the diagram:
the functions on its sets at the vertices with `m` ones, with the differential that is the sum, with
signs, of the pull-backs along the edges. -/
theorem nonempty_reducedCohomology_linearEquiv (S : Type) [CommRing S]
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
    {X : FormalSuspension.{0}} (h : IsFlowRealization F X) (sg : (Fin n → Bool) → Fin n → ℤ)
    (h₁ : ∀ s c, sg s c * sg s c = 1)
    (h₂ : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sg s c * sg (Function.update s c true) c' = -(sg s c' * sg (Function.update s c' true) c)) :
    (∀ i < 0, Subsingleton (X.reducedCohomology S S i)) ∧
      ∀ m : ℕ, Nonempty (X.reducedCohomology S S m ≃ₗ[S]
        (LinearMap.ker (CubeCochain.differential F S S sg m) ⧸
          (FilteredCohomology.coboundaries (CubeCochain.differential F S S sg) m).comap
            (LinearMap.ker (CubeCochain.differential F S S sg m)).subtype)) :=
  h.nonempty_linearEquiv_cochain S sg h₁ h₂

/-- **The case of a link diagram**: let `F` be the Khovanov functor of an oriented link diagram in
the quantum grading `j`. The realisations of its flow category, desuspended once for every negative
crossing, have the Khovanov homology of the diagram as their reduced cohomology. -/
theorem nonempty_reducedCohomology_linearEquiv_homology (S : Type) [CommRing S] {D : Diagram.PD}
    {o : D.Orientation} {j : ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
    (hF : KhovanovB.IsBurnsideFunctor D o {j} F) {X : FormalSuspension.{0}}
    (h : IsFlowRealization F X) (i : ℤ) :
    Nonempty ((X.suspend (-(univ.filter fun c : Fin D.numCrossings =>
      D.sign o c = -1).card)).reducedCohomology S S i ≃ₗ[S] KhovanovB.homology S D o i j) := by
  have hX : IsFlowSpectrum D o {j} _ := ⟨F, X, hF, h, rfl⟩
  obtain ⟨X', h', e⟩ := hX.exists_isSpectrum
  exact ⟨(hX.nonempty_reducedCohomology_linearEquiv h' e S S i).some.trans
    (h'.nonempty_reducedCohomology_linearEquiv_homology S i).some⟩

/-- **The two-level example**: let a diagram have one element at each end of an edge, and let there
be `m` morphisms between them in the flow category. Then the cell of dimension one of a realisation
is attached with the degree `m`: the reduced cohomology in degree `1` is `ℤ / m`, and it is zero in
degree `0` unless `m = 0`. -/
theorem reducedCohomology_edge
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0}}
    {X : FormalSuspension.{0}} (h : IsFlowRealization F X)
    [Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier] {m : ℕ}
    (hm : Nat.card ((mk ⟨fun _ => true⟩ default : FlowCategory F) ⟶ mk ⟨fun _ => false⟩ default) =
      m) :
    Nonempty (X.reducedCohomology ℤ ℤ 1 ≃ₗ[ℤ] ZMod m) ∧
      (m ≠ 0 → Subsingleton (X.reducedCohomology ℤ ℤ 0)) := by
  have hA : Nat.card (F.map CubePlus.edgeOne.toLoc).carrier = m := by
    rw [← hm, card_hom_of_edge CubePlus.edgeOne
      (by decide : dropped (⟨fun _ => true⟩ : Cube 1) ⟨fun _ => false⟩ = {0})]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ =>
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩)).symm
  obtain ⟨R⟩ := nonempty_spatialRefinement (chainLengthLE_cube 1) F 1 le_rfl
  obtain ⟨e₀⟩ := h.nonempty_reducedCohomology_linearEquiv R ℤ ℤ 0
  obtain ⟨e₁⟩ := h.nonempty_reducedCohomology_linearEquiv R ℤ ℤ 1
  obtain ⟨e₀'⟩ := R.nonempty_reducedCohomology_realization_one_zero_equiv ℤ ℤ
  obtain ⟨e₁'⟩ := R.nonempty_reducedCohomology_realization_one_one_equiv ℤ ℤ
  obtain ⟨e₂⟩ := Correspondence.nonempty_quotient_range_pullback_linearEquiv_zmod
    (F.map CubePlus.edgeOne.toLoc)
  subst hA
  refine ⟨⟨(e₁.trans e₁').trans e₂⟩, fun hm => ?_⟩
  have := Submodule.subsingleton_iff_eq_bot.2 (LinearMap.ker_eq_bot.2
    (Correspondence.injective_pullback_of_subsingleton (F.map CubePlus.edgeOne.toLoc) ℤ ℤ
      fun a ha => (smul_eq_zero.1 ha).resolve_left hm))
  exact (e₀.trans e₀').toEquiv.subsingleton

/-- Every number of morphisms occurs: there is a realisation with the cohomology of the Moore
spectrum of `ℤ / m`. -/
theorem exists_reducedCohomology_linearEquiv_zmod (m : ℕ) :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0})
      (X : FormalSuspension.{0}), IsFlowRealization F X ∧
        Nonempty (X.reducedCohomology ℤ ℤ 1 ≃ₗ[ℤ] ZMod m) := by
  let A : Correspondence onePoint.{0} onePoint.{0} :=
    ⟨Fin m, inferInstance, fun _ => PUnit.unit, fun _ => PUnit.unit⟩
  obtain ⟨X, hX⟩ := exists_isFlowRealization (cubeArrowFunctor A)
  have hu : Unique PUnit.{1} := inferInstance
  refine ⟨_, X, hX, (@reducedCohomology_edge _ X hX hu hu m ?_).1⟩
  rw [card_hom_of_edge CubePlus.edgeOne
    (by decide : dropped (⟨fun _ => true⟩ : Cube 1) ⟨fun _ => false⟩ = {0}),
    cubeArrowFunctor_map A]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => ⟨rfl, rfl⟩)).trans (Nat.card_fin m)

end Values

end StatementNotions.FlowFramingSanity
