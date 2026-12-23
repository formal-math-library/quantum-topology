import Canon.Other.Proofs.Lemmas.TQFT.Surface.PieceOperator

/-!
# Which ends the parts of a bordism reach

A bordism is or is not such that every non-empty clopen part of it meets its incoming, or its
outgoing, end. Up to equivalence and diffeomorphisms of the ends, cylinders beside one connected
bordism have this property exactly if the connected bordism has that end non-empty, and they fall
apart into the cylinders and the connected bordism.

## Main definitions

* `Canon.Bordism.PartsMeetIn`, `Canon.Bordism.PartsMeetOut`.

## Main results

* `Canon.TQFT.partsMeetIn_iff_of_homMk_eq`, `Canon.TQFT.partsMeetOut_iff_of_homMk_eq`;
* `Canon.TQFT.exists_clopen_of_homMk_eq`, `Canon.TQFT.connectedSpace_of_homMk_eq`.
-/

open Set Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- Every non-empty clopen part of the bordism meets the incoming boundary. -/
def PartsMeetIn (W : Bordism X Y) : Prop :=
  ∀ K : Set W.carrier, IsClopen K → K.Nonempty → ∃ x, W.inCollar (x, 0) ∈ K

/-- Every non-empty clopen part of the bordism meets the outgoing boundary. -/
def PartsMeetOut (W : Bordism X Y) : Prop :=
  ∀ K : Set W.carrier, IsClopen K → K.Nonempty → ∃ y, W.outCollar (y, 0) ∈ K

end Bordism

namespace TQFT

open Bordism

/-- A predicate on points of the ends that is the preimage of one on the other end transfers. -/
theorem meets_iff_of_homeomorph {S T M N : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {a : M → S} {b : N → T} (Φ : S ≃ₜ T) (e : M ≃ N) (h : ∀ x, Φ (a x) = b (e x)) :
    (∀ K : Set S, IsClopen K → K.Nonempty → ∃ x, a x ∈ K) ↔
      ∀ K : Set T, IsClopen K → K.Nonempty → ∃ x, b x ∈ K := by
  constructor
  · intro hS K hK hne
    obtain ⟨x, hx⟩ := hS (Φ ⁻¹' K) (hK.preimage Φ.continuous) (hne.preimage Φ.surjective)
    exact ⟨e x, h x ▸ hx⟩
  · intro hT K hK hne
    obtain ⟨y, hy⟩ := hT (Φ.symm ⁻¹' K) (hK.preimage Φ.symm.continuous)
      (hne.preimage Φ.symm.surjective)
    refine ⟨e.symm y, ?_⟩
    rw [show a (e.symm y) = Φ.symm (b y) by
      rw [Φ.eq_symm_apply, h, e.apply_symm_apply]]
    exact hy

/-- Clopen parts of two spaces side by side all meet the image of a map given side by side exactly
if they do on each side. -/
theorem meets_sum_iff {S T M N : Type*} [TopologicalSpace S] [TopologicalSpace T] (a : M → S)
    (b : N → T) :
    (∀ K : Set (S ⊕ T), IsClopen K → K.Nonempty → ∃ x, Sum.map a b x ∈ K) ↔
      (∀ K : Set S, IsClopen K → K.Nonempty → ∃ x, a x ∈ K) ∧
        ∀ K : Set T, IsClopen K → K.Nonempty → ∃ x, b x ∈ K := by
  refine ⟨fun h ↦ ⟨fun K hK hne ↦ ?_, fun K hK hne ↦ ?_⟩, fun ⟨hS, hT⟩ K hK hne ↦ ?_⟩
  · obtain ⟨x | x, hx⟩ := h (Sum.inl '' K) ⟨isClosedMap_inl _ hK.1, isOpenMap_inl _ hK.2⟩
      (hne.image _)
    · exact ⟨x, Sum.inl_injective.mem_set_image.1 hx⟩
    · obtain ⟨z, -, hz⟩ := hx
      cases hz
  · obtain ⟨x | x, hx⟩ := h (Sum.inr '' K) ⟨isClosedMap_inr _ hK.1, isOpenMap_inr _ hK.2⟩
      (hne.image _)
    · obtain ⟨z, -, hz⟩ := hx
      cases hz
    · exact ⟨x, Sum.inr_injective.mem_set_image.1 hx⟩
  · obtain ⟨z | z, hz⟩ := hne
    · obtain ⟨x, hx⟩ := hS _ (hK.preimage continuous_inl) ⟨z, hz⟩
      exact ⟨Sum.inl x, hx⟩
    · obtain ⟨x, hx⟩ := hT _ (hK.preimage continuous_inr) ⟨z, hz⟩
      exact ⟨Sum.inr x, hx⟩

/-- Each clopen part of a product with a connected space meets each slice. -/
theorem meets_prodMk {M I : Type*} [TopologicalSpace M] [TopologicalSpace I] [PreconnectedSpace I]
    (s : I) (K : Set (M × I)) (hK : IsClopen K) (hne : K.Nonempty) : ∃ x, (x, s) ∈ K := by
  obtain ⟨⟨x, u⟩, hu⟩ := hne
  exact ⟨x, eq_univ_iff_forall.1
    ((hK.preimage (f := fun v : I ↦ (x, v)) (by fun_prop)).eq_univ ⟨u, hu⟩) s⟩

/-- Each clopen part of a connected space meets the image of a map from a non-empty one. -/
theorem meets_of_connected {S M : Type*} [TopologicalSpace S] [PreconnectedSpace S] [Nonempty M]
    (a : M → S) (K : Set S) (hK : IsClopen K) (hne : K.Nonempty) : ∃ x, a x ∈ K :=
  ⟨Classical.arbitrary M, by rw [hK.eq_univ hne]; exact mem_univ _⟩

section Model

variable {X Y R M₁ N₁ : Bord 1} {W : Bordism X.manifold Y.manifold}
  {K : Bordism M₁.manifold N₁.manifold}
  {σ₀ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (R ⊗ M₁).manifold.carrier} {hσ₀}
  {σ₁ : (R ⊗ N₁).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.manifold.carrier} {hσ₁}

/-- A bordism that is cylinders beside another, up to diffeomorphisms of the ends, is homeomorphic
to their union, compatibly with both ends. -/
theorem exists_homeomorph_of_homMk_eq (he : Bord.homMk W =
      Bord.ofDiffeomorph σ₀ hσ₀ ≫ (R ◁ Bord.homMk K) ≫ Bord.ofDiffeomorph σ₁ hσ₁) :
    ∃ Φ : (R.manifold.carrier × Icc (0 : ℝ) 1) ⊕ K.carrier ≃ₜ W.carrier,
      (∀ x, W.inCollar (x, 0) = Φ (Sum.map (fun r ↦ (r, ⟨0, by norm_num⟩))
        (fun m ↦ K.inCollar (m, 0)) (σ₀ x))) ∧
      ∀ y, W.outCollar (y, 0) = Φ (Sum.map (fun r ↦ (r, ⟨1, by norm_num⟩))
        (fun n ↦ K.outCollar (n, 0)) (σ₁.symm y)) := by
  let c := Bordism.cylinder (Diffeomorph.refl (𝓡 1) R.manifold.carrier ∞)
    (isOrientationPreserving_id R.manifold.orientation)
  have he' : Bord.homMk W = Bord.homMk (((c.sum K).postcomp σ₁ hσ₁).precomp σ₀ hσ₀) := by
    rw [he, show R ◁ Bord.homMk K = Bord.homMk (c.sum K) from rfl]
    exact (congrArg _ (Bord.homMk_comp_ofDiffeomorph _ σ₁ hσ₁)).trans
      (Bord.ofDiffeomorph_comp_homMk _ σ₀ hσ₀)
  obtain ⟨Φ, -, hi, ho⟩ := Bord.homMk_eq_iff.1 he'.symm
  refine ⟨Φ.toHomeomorph, fun x ↦ ?_, fun y ↦ ?_⟩
  · refine ((hi x).eq_of_nhds).symm.trans (congrArg Φ ?_)
    show (c.sum K).inCollar (σ₀ x, 0) = _
    rcases σ₀ x with r | m
    exacts [congrArg Sum.inl (Manifold.cylinderCollarBot_zero r), rfl]
  · refine ((ho y).eq_of_nhds).symm.trans (congrArg Φ ?_)
    show (c.sum K).outCollar (σ₁.symm y, 0) = _
    rcases σ₁.symm y with r | n
    exacts [congrArg Sum.inl (Manifold.cylinderCollarTop_zero r), rfl]

/-- The cylinders and the other bordism are separated by a clopen set. -/
theorem exists_clopen_of_homMk_eq (he : Bord.homMk W =
      Bord.ofDiffeomorph σ₀ hσ₀ ≫ (R ◁ Bord.homMk K) ≫ Bord.ofDiffeomorph σ₁ hσ₁) :
    ∃ S : Set W.carrier, IsClopen S ∧ (∀ x, W.inCollar (x, 0) ∈ S ↔ (σ₀ x).isLeft) ∧
      ∀ y, W.outCollar (y, 0) ∈ S ↔ (σ₁.symm y).isLeft := by
  obtain ⟨Φ, hi, ho⟩ := exists_homeomorph_of_homMk_eq he
  refine ⟨Φ '' range Sum.inl, ⟨Φ.isClosed_image.2 isClopen_range_inl.1,
    Φ.isOpen_image.2 isClopen_range_inl.2⟩, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [hi, Φ.injective.mem_set_image]
    rcases σ₀ x with r | m <;> simp
  · rw [ho, Φ.injective.mem_set_image]
    rcases σ₁.symm y with r | n <;> simp

variable [ConnectedSpace K.carrier]

/-- Cylinders beside a connected bordism have all parts meeting the incoming end exactly if the
connected one has such an end. -/
theorem partsMeetIn_iff_of_homMk_eq (he : Bord.homMk W =
      Bord.ofDiffeomorph σ₀ hσ₀ ≫ (R ◁ Bord.homMk K) ≫ Bord.ofDiffeomorph σ₁ hσ₁) :
    W.PartsMeetIn ↔ Nonempty M₁.manifold.carrier := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  obtain ⟨Φ, hi, -⟩ := exists_homeomorph_of_homMk_eq he
  have hK : (∀ S : Set K.carrier, IsClopen S → S.Nonempty →
      ∃ m, K.inCollar (m, 0) ∈ S) ↔ Nonempty M₁.manifold.carrier :=
    ⟨fun h ↦ let ⟨m, _⟩ := h univ isClopen_univ univ_nonempty; ⟨m⟩,
      fun _ ↦ meets_of_connected _⟩
  let s : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  refine ((meets_iff_of_homeomorph Φ σ₀.toEquiv.symm
    (a := Sum.map (fun r : R.manifold.carrier ↦ (r, s)) fun m ↦ K.inCollar (m, 0)) fun z ↦
        ?_).symm.trans
    (meets_sum_iff _ _)).trans ((and_iff_right (meets_prodMk s)).trans hK)
  exact (congrArg Φ (congrArg (Sum.map _ _) (σ₀.apply_symm_apply z).symm)).trans (hi _).symm

/-- Cylinders beside a connected bordism have all parts meeting the outgoing end exactly if the
connected one has such an end. -/
theorem partsMeetOut_iff_of_homMk_eq (he : Bord.homMk W =
      Bord.ofDiffeomorph σ₀ hσ₀ ≫ (R ◁ Bord.homMk K) ≫ Bord.ofDiffeomorph σ₁ hσ₁) :
    W.PartsMeetOut ↔ Nonempty N₁.manifold.carrier := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  obtain ⟨Φ, -, ho⟩ := exists_homeomorph_of_homMk_eq he
  have hK : (∀ S : Set K.carrier, IsClopen S → S.Nonempty →
      ∃ m, K.outCollar (m, 0) ∈ S) ↔ Nonempty N₁.manifold.carrier :=
    ⟨fun h ↦ let ⟨m, _⟩ := h univ isClopen_univ univ_nonempty; ⟨m⟩,
      fun _ ↦ meets_of_connected _⟩
  let s : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  refine ((meets_iff_of_homeomorph Φ σ₁.toEquiv
    (a := Sum.map (fun r : R.manifold.carrier ↦ (r, s)) fun m ↦ K.outCollar (m, 0)) fun z ↦
        ?_).symm.trans
    (meets_sum_iff _ _)).trans ((and_iff_right (meets_prodMk s)).trans hK)
  exact (congrArg Φ (congrArg (Sum.map _ _) (σ₁.symm_apply_apply z).symm)).trans (ho _).symm

/-- Without cylinders the bordism is connected. -/
theorem connectedSpace_of_homMk_eq [IsEmpty R.manifold.carrier] (he : Bord.homMk W =
      Bord.ofDiffeomorph σ₀ hσ₀ ≫ (R ◁ Bord.homMk K) ≫ Bord.ofDiffeomorph σ₁ hσ₁) :
    ConnectedSpace W.carrier := by
  obtain ⟨Φ, -, -⟩ := exists_homeomorph_of_homMk_eq he
  exact ((Homeomorph.emptySum _ _).symm.trans Φ).surjective.connectedSpace
    ((Homeomorph.emptySum _ _).symm.trans Φ).continuous

end Model

end TQFT

end Canon
