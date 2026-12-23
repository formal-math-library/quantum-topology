import Canon.Other.Proofs.Lemmas.Topology.GaugeMonodromy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Values on tiles from values around points

Let closed sets `A t` cover a simply connected space so that each point has a neighbourhood whose
points lie in no other tiles than the point itself. If around each point group elements are given
for the tiles there, compatible up to a constant left factor, then there are elements for all the
tiles that agree with them around every point, and they are unique up to a constant left factor.
-/

noncomputable section

open Filter Set Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- On a simply connected space local gauges come from one function. -/
theorem LocalGauges.exists_global [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {ι : Type*} (L : LocalGauges X G ι) :
    ∃ s : X → G, ∀ i, ∀ x ∈ L.baseSet i,
      ∀ᶠ y in 𝓝 x, s y * (L.gauge i y)⁻¹ = s x * (L.gauge i x)⁻¹ := by
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  refine ⟨fun x => L.holonomy (.mk (PathConnectedSpace.somePath x₀ x)), fun i x hx => ?_⟩
  obtain ⟨W, ⟨hW, hxW, hWc⟩, hWi⟩ := (isOpen_isPathConnected_basis x).mem_iff.1
    ((L.isOpen_baseSet i).mem_nhds hx)
  filter_upwards [hW.mem_nhds hxW] with y hy
  have hJ := hWc.joinedIn x hxW y hy
  have hpar : L.IsParallel hJ.somePath fun t => L.gauge i (hJ.somePath t) := fun s =>
    ⟨i, hWi (hJ.somePath_mem s), Eventually.of_forall fun t => by simp⟩
  have hhol := L.eq_mul_holonomy hpar
  simp only [Path.source, Path.target] at hhol
  have hsum : L.holonomy (.mk (PathConnectedSpace.somePath x₀ y)) =
      L.holonomy (.mk (PathConnectedSpace.somePath x₀ x)) * L.holonomy (.mk hJ.somePath) := by
    rw [← L.holonomy_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact congrArg L.holonomy
      (Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic _ _))
  simp only [hsum, hhol, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

variable {T : Type*} {A : T → Set X} {q : X → T → G}

/-- Values around points that agree up to constants come from values on the tiles. -/
theorem exists_tileValue [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hcover : ∀ x, ∃ t, x ∈ A t) (hopen : ∀ x, IsOpen {y | ∀ t, y ∈ A t → x ∈ A t})
    (hconn : ∀ t, IsPreconnected (A t))
    (hq : ∀ x y, (∀ t, y ∈ A t → x ∈ A t) → ∀ t t', y ∈ A t → y ∈ A t' →
      q x t * (q y t)⁻¹ = q x t' * (q y t')⁻¹) :
    ∃ Φ : T → G, ∀ x t t', x ∈ A t → x ∈ A t' →
      Φ t * (q x t)⁻¹ = Φ t' * (q x t')⁻¹ := by
  classical
  choose τ hτ using hcover
  let L : LocalGauges X G X :=
    { baseSet := fun z => {y | ∀ t, y ∈ A t → z ∈ A t}
      isOpen_baseSet := hopen
      exists_mem := fun x => ⟨x, fun t ht => ht⟩
      gauge := fun z y => q z (τ y)
      eventually_eq := fun i j x hx => by
        filter_upwards [(hopen x).mem_nhds fun t ht => ht] with y hy
        have h1 := hq i x hx.1 _ _ (hy _ (hτ y)) (hτ x)
        have h2 := hq j x hx.2 _ _ (hy _ (hτ y)) (hτ x)
        rw [mul_inv_eq_iff_eq_mul] at h1 h2
        simp [h1, h2, mul_assoc] }
  obtain ⟨s, hs⟩ := L.exists_global
  let v : X → T → G := fun y t => s y * (q y (τ y))⁻¹ * q y t
  have hv : ∀ t x, x ∈ A t → ∀ᶠ y in 𝓝 x, y ∈ A t → v y t = v x t := fun t x hxt => by
    filter_upwards [hs x x fun t ht => ht, (hopen x).mem_nhds fun t ht => ht] with y hy hyU hyt
    have h := hq x y hyU _ _ (hτ y) hyt
    simp only [v, L] at hy ⊢
    rw [mul_inv_eq_iff_eq_mul] at hy h
    simp [hy, h, mul_assoc]
  have hconst : ∀ t x y, x ∈ A t → y ∈ A t → v x t = v y t := fun t x y hx hy => by
    let _ : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    refine (hconn t).constant (f := fun z => v z t) (fun z hz => ?_) hx hy
    refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => v z t) ?_ rfl
    exact eventually_nhdsWithin_iff.2 (hv t z hz)
  refine ⟨fun t => if h : (A t).Nonempty then v h.some t else 1, fun x t t' ht ht' => ?_⟩
  simp only
  rw [dif_pos ⟨x, ht⟩, dif_pos ⟨x, ht'⟩, hconst t _ x (Set.Nonempty.some_mem ⟨x, ht⟩) ht,
    hconst t' _ x (Set.Nonempty.some_mem ⟨x, ht'⟩) ht']
  simp [v, mul_assoc]

/-- Two systems of values that agree around every point differ by a constant left factor. -/
theorem tileValue_unique [PreconnectedSpace X] (hcover : ∀ x, ∃ t, x ∈ A t)
    (hopen : ∀ x, IsOpen {y | ∀ t, y ∈ A t → x ∈ A t}) {Φ Ψ : T → G}
    (hΦ : ∀ x t t', x ∈ A t → x ∈ A t' → Φ t * (q x t)⁻¹ = Φ t' * (q x t')⁻¹)
    (hΨ : ∀ x t t', x ∈ A t → x ∈ A t' → Ψ t * (q x t)⁻¹ = Ψ t' * (q x t')⁻¹)
    {t t' : T} (ht : (A t).Nonempty) (ht' : (A t').Nonempty) :
    Ψ t * (Φ t)⁻¹ = Ψ t' * (Φ t')⁻¹ := by
  classical
  choose τ hτ using hcover
  have heq : ∀ x t, x ∈ A t → Ψ t * (Φ t)⁻¹ = Ψ (τ x) * (Φ (τ x))⁻¹ := fun x t ht => by
    have h1 := hΦ x t _ ht (hτ x)
    have h2 := hΨ x t _ ht (hτ x)
    rw [mul_inv_eq_iff_eq_mul] at h1 h2
    simp [h1, h2, mul_assoc]
  have hloc : IsLocallyConstant fun x => Ψ (τ x) * (Φ (τ x))⁻¹ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      filter_upwards [(hopen x).mem_nhds fun t ht => ht] with y hy
      exact heq x _ (hy _ (hτ y))
  obtain ⟨x, hx⟩ := ht
  obtain ⟨y, hy⟩ := ht'
  rw [heq x t hx, heq y t' hy]
  exact hloc.apply_eq_of_preconnectedSpace x y

end Canon

end
