/-
The holonomy of the fibre of the mapping torus, given hyperbolisation.
-/
import Canon.Bridge.Proofs.Surface.PunctureNormal.DiscNormal
import Canon.Bridge.Proofs.Surface.PunctureNormal.MappingTorusExterior
import Canon.Hyperbolic.DeckHolonomy
import Canon.Hyperbolic.FiniteVolume
import Canon.Lemmas.Manifold3.IrreducibleInterior
import Canon.Lemmas.Topology.MappingTorus.OpenIsotopy
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.ExteriorTransfer
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.GivenHolonomy
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.Irreducible
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.NotExceptional
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.OrientedStructure

/-!
# Existence of the holonomy of the fibre, given hyperbolisation

The mapping torus of a homotopically aperiodic diffeomorphism of a punctured surface is the
interior of a compact Haken manifold bounded by tori, atoroidal and neither of the exceptional
interval bundles.  Hyperbolisation gives it a complete structure of finite volume, so there is a
holonomy of the fibre on the deck group.

Route: isotope the diffeomorphism to one rigid on discs, cut off the tori, check the hypotheses of
hyperbolisation (irreducible through the universal cover, tori through the cusp components), and
carry the structure back by the homeomorphisms.

## Main results

* `QuantumTeichmuller.exists_isDeckHolonomy_of_hyperbolisation`
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace QuantumTeichmuller

/-- A subgroup that a map with a left inverse carries into a peripheral subgroup lies in one. -/
private theorem exists_le_peripheralSubgroupB_of_retraction {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (ρ : C(X, Z)) (r : C(Z, X)) (hid : ∀ x, r (ρ x) = x) {A : Set Z}
    {B : Set X} (hr : MapsTo r A B) {x : X} {H : Subgroup (FundamentalGroup X x)} {a : A}
    (γ : Path (a : Z) (ρ x))
    (hH : H.map (FundamentalGroup.map ρ x) ≤ FundamentalGroup.peripheralSubgroupB A a γ) :
    ∃ (b : B) (δ : Path (b : X) x), H ≤ FundamentalGroup.peripheralSubgroupB B b δ := by
  refine ⟨⟨r a, hr a.2⟩, (γ.map r.continuous).cast rfl (hid x).symm, fun g hg => ?_⟩
  obtain ⟨l, hl⟩ := (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop A a γ _).1
    (hH (Subgroup.mem_map_of_mem _ hg))
  induction g using Quotient.inductionOn with
  | _ η =>
  have h : (η.map ρ.continuous).Homotopic
      (γ.symm.trans ((l.map continuous_subtype_val).trans γ)) :=
    Path.Homotopic.Quotient.exact hl
  let r' : C(A, B) := ⟨fun z => ⟨r z, hr z.2⟩,
    (r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).2
    ⟨l.map r'.continuous, Path.Homotopic.Quotient.eq.2 ?_⟩
  obtain ⟨F⟩ := h.map r
  exact ⟨(F.pathCast (hid x).symm (hid x).symm).cast
    (by ext t; exact hid _) (by ext t; simp [Path.trans_apply]; rfl)⟩

/-- A set which is carried into a `π₁`-injective one by a map with a left inverse carrying that
back is `π₁`-injective. -/
private theorem isPi1Injective_of_retraction {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (ρ : C(X, Z)) (r : C(Z, X)) (hid : ∀ x, r (ρ x) = x) {A : Set Z}
    {B : Set X} (hρ : MapsTo ρ B A) (hr : MapsTo r A B) (hA : Manifold3.IsPi1Injective A) :
    Manifold3.IsPi1Injective B := by
  intro b u v huv
  induction u using Quotient.inductionOn with
  | _ u =>
  induction v using Quotient.inductionOn with
  | _ v =>
  have h : (u.map continuous_subtype_val).Homotopic (v.map continuous_subtype_val) :=
    Path.Homotopic.Quotient.exact huv
  let ρ' : C(B, A) := ⟨fun z => ⟨ρ z, hρ z.2⟩,
    (ρ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let r' : C(A, B) := ⟨fun z => ⟨r z, hr z.2⟩,
    (r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h' : (u.map ρ'.continuous).Homotopic (v.map ρ'.continuous) :=
    Path.Homotopic.Quotient.exact (hA (ρ' b)
      (a₁ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (u.map ρ'.continuous)))
      (a₂ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (v.map ρ'.continuous)))
      (Path.Homotopic.Quotient.eq.2 (h.map ρ)))
  obtain ⟨F⟩ := h'.map r'
  exact Path.Homotopic.Quotient.eq.2 ⟨(F.pathCast (Subtype.ext (hid _).symm)
    (Subtype.ext (hid _).symm)).cast (by ext t; exact hid _) (by ext t; exact hid _)⟩

/-- The complement of the discs is connected and has a free group of rank two in its fundamental
group. -/
private theorem exists_freeGroup_compl_discs {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [T2Space Y] [PathConnectedSpace S] {g m : ℕ} (hY : Surface.IsOfType Y g 0 0)
    (hg : 2 < 2 * g + (m + 1)) {j : S → Y} (hje : IsOpenEmbedding j)
    {D : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) → Y} (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i l => Disjoint (range (D i)) (range (D l)))
    (hj : range j = (range fun i => D i 0)ᶜ) :
    ConnectedSpace ↥(⋃ i, D i '' ball 0 1)ᶜ ∧
      ∃ x : ↥(⋃ i, D i '' ball 0 1)ᶜ, ∃ φ : FreeGroup (Fin 2) →* FundamentalGroup _ x,
        Injective φ := by
  have hKj : ∀ x : ↥(⋃ i, D i '' ball 0 1)ᶜ, (x : Y) ∈ range j := fun x => by
    rw [hj]
    rintro ⟨i, hi⟩
    exact x.2 (mem_iUnion.2 ⟨i, 0, mem_ball_self one_pos, hi⟩)
  let κ : C(↥(⋃ i, D i '' ball 0 1)ᶜ, S) := ⟨fun x =>
    hje.isEmbedding.toHomeomorph.symm ⟨x, hKj x⟩,
    hje.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hjκ : ∀ x, j (κ x) = x := fun x =>
    congrArg Subtype.val (hje.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hdisj' : Pairwise fun i l => Disjoint (D i '' closedBall 0 1) (D l '' closedBall 0 1) :=
    fun i l h => (hdisj h).mono (image_subset_range _ _) (image_subset_range _ _)
  obtain ⟨he, hhe⟩ := Surface.exists_homotopyEquiv_compl_balls hD hdisj' hje.isEmbedding hj κ
    (by rw [funext hjκ]; exact IsEmbedding.subtypeVal) (by rw [funext hjκ]; exact Subtype.range_coe)
  obtain ⟨s⟩ : Nonempty S := PathConnectedSpace.nonempty
  have : PathConnectedSpace ↥(⋃ i, D i '' ball 0 1)ᶜ := by
    obtain ⟨H⟩ := he.left_inv
    have hh : ∀ a, Joined (he.invFun (he.toFun a)) a := fun a => ⟨H.evalAt a⟩
    exact ⟨⟨he.invFun s⟩, fun a b => (hh a).symm.trans
      (((PathConnectedSpace.joined (he.toFun a) (he.toFun b)).map he.invFun.continuous).trans
        (hh b))⟩
  refine ⟨inferInstance, he.invFun s, ?_⟩
  obtain ⟨ψ, -⟩ := Surface.exists_mulEquiv_freeGroup_punctured hY hje.isEmbedding hD hdisj' hj
    (he (he.invFun s))
  obtain ⟨e⟩ : Nonempty (Fin 2 ↪ (Fin g ⊕ Fin g) ⊕ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let χ := ψ.symm.trans (FundamentalGroup.mulEquivOfHomotopyEquiv he (he.invFun s)).symm
  exact ⟨χ.toMonoidHom.comp (FreeGroup.map e),
    fun a b h => FreeGroup.map_injective e.injective (χ.injective h)⟩

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {G C E : Type} [Group G] [CircularOrder C] [MulAction G C]
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {π : E → S} {cusp : C → Filter E}
  {ι₀ : S → Sbar} {g k n : ℕ}

/-- **The mapping torus is hyperbolic, given hyperbolisation**: it has an oriented complete
structure of finite volume and a holonomy of the fibre on the deck group. -/
theorem exists_isDeckHolonomy_of_hyperbolisation
    (hyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
      [CompactSpace M] [ConnectedSpace M],
      Manifold.IsOrientableB (𝓡∂ 3) M → Manifold3.IsIrreducible M →
      Manifold3.HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
      Manifold3.IsPi1Injective (TopManifold.boundary 3 M) → ∀ x : M,
      (∀ H : Subgroup (FundamentalGroup M x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K) →
      Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
        (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
          Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
        Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)
    (hS : Surface.IsPuncturedSurface ι₀ g k) (hk : 1 ≤ k) (hgk : 2 < 2 * g + k)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) (T₀ : FareySet.IdealTriangulation G π cusp (Fin n))
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hφ : o.Preserves o φ)
    (hap : φ.toHomeomorph.IsHomotopicallyAperiodic) :
    (∃ K : Hyperbolic.CompleteStructure (MappingTorusB φ.toHomeomorph),
      Hyperbolic.IsOrientedFor o φ.toHomeomorph K ∧ K.volume < ⊤) ∧
      ∃ r, Hyperbolic.IsDeckHolonomy o φ.toHomeomorph T₀.isQuotientCoveringMap r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨Y, _, _, _, _, _, _, oY, Φ, F, σ, j, f, H, hY, hΦ, hd, hje, hj, hF, hperm, hjf, hH,
    hH', hH0, hH1⟩ := hS.isOfType.exists_discNormal o φ hφ
  have hD : ∀ i, IsOpenEmbedding (Φ i) := fun i =>
    Manifold.isOpenEmbedding_of_source_eq_univ (hΦ i)
  have hf : ∀ i s v, ‖v‖ ≤ 2 → j s = Φ i v → j (f s) = Φ (σ i) v := fun i s v hv h => by
    rw [hjf, h, hperm i v hv]
  have hapf : f.IsHomotopicallyAperiodic := (Homeomorph.isHomotopicallyAperiodic_congr
    ⟨{ toFun := fun a => H a.1 a.2
       continuous_toFun := hH.comp
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
       map_zero_left := fun s => hH0 s
       map_one_left := fun s => hH1 s }⟩).1 hap
  have : T2Space S := hje.isEmbedding.t2Space
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨X, -, ⟨eX⟩⟩ := exists_freeGroup_mulEquiv hS (by omega) T₀.isQuotientCoveringMap
  have : IsFreeGroup G := IsFreeGroup.ofMulEquiv eX
  obtain ⟨hconn, x₁, ψ, hψ⟩ := exists_freeGroup_compl_discs hY hgk hje hD hd hj
  -- the compact manifold
  obtain ⟨G', hG', M, _, _, _, _, _, _, _, q, hq, hor, htori, hne, hbd⟩ :=
    Manifold.exists_mappingTorus_compl_discs oY hΦ hd F hF σ hperm
  obtain ⟨ρ, r, hid, hρB, hrB, ⟨eint⟩⟩ :=
    FareySet.exists_exterior_comparison hje hD hd hj hf hjf hG' hq hbd
  obtain ⟨eφ⟩ := (MappingTorusB.isPresentation_mk φ.toHomeomorph).nonempty_homeomorph_of_continuous_isotopy
    (MappingTorusB.isPresentation_mk f) hH hH' hH0 hH1
  have hirr : Manifold3.IsIrreducible M := by
    refine Manifold3.isIrreducible_of_compl_boundary fun c hc => ?_
    let e := eint.trans eφ.symm
    have h := Manifold3.Transport.boundsBall_image e.symm
      (hS.isIrreducible_mappingTorus (by omega) φ.toHomeomorph (e ∘ c) (e.isOpenEmbedding.comp hc))
    convert h using 1
    ext y
    simp [mem_image]
  have hinj := isPi1Injective_of_retraction ρ r hid hρB hrB
    (T₀.isPi1Injective_rimTori hje hD hd hj hf hY hgk)
  obtain ⟨x⟩ : Nonempty M := ⟨hne.some⟩
  have hperiph : ∀ H : Subgroup (FundamentalGroup M x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K := fun H' ⟨eH⟩ => by
    have hρinj : Injective (FundamentalGroup.map ρ x) := fun u v huv => by
      induction u using Quotient.inductionOn with
      | _ u =>
      induction v using Quotient.inductionOn with
      | _ v =>
      have h : (u.map ρ.continuous).Homotopic (v.map ρ.continuous) :=
        Path.Homotopic.Quotient.exact huv
      obtain ⟨P⟩ := h.map r
      exact Path.Homotopic.Quotient.eq.2 ⟨(P.pathCast (hid _).symm (hid _).symm).cast
        (by ext t; exact hid _) (by ext t; exact hid _)⟩
    obtain ⟨a, γ, hle⟩ := T₀.exists_le_peripheralSubgroupB_rimTori hje hD hd hj hf hapf (ρ x)
      (H'.map (FundamentalGroup.map ρ x))
      ⟨(H'.equivMapOfInjective _ hρinj).symm.trans eH⟩
    obtain ⟨b, δ, hb⟩ := exists_le_peripheralSubgroupB_of_retraction ρ r hid hrB γ hle
    refine ⟨_, ⟨b, δ, rfl⟩, _, ⟨1, rfl⟩, fun g hg => ⟨g, hb hg, ?_⟩⟩
    show MulAut.conj (1 : FundamentalGroup M x) g = g
    rw [_root_.map_one, MulAut.one_apply]
  rcases hyp M hor hirr htori hne hinj x hperiph with h | h | h
  · exact ((hq.isEmpty_homeomorph_torusProduct hψ).false h.some).elim
  · exact (hq.not_exists_isIBundle_kleinBottle hψ h).elim
  · obtain ⟨K, hΓ, -, -, hvol⟩ := h
    exact exists_orientedStructure_and_deckHolonomy hS o φ.toHomeomorph T₀.isQuotientCoveringMap
      (K.transport (eφ.trans eint.symm)) hΓ hvol

end QuantumTeichmuller

end
