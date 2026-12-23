/-
Tests for the Birman–Craggs homomorphisms.
-/
import Canon.Surface.BirmanCraggs
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Skein.AnnulusStandard
import Canon.Lemmas.StableMappingClass.BirmanCraggs.HomologySphere
import Canon.Lemmas.StableMappingClass.BirmanCraggs.Isotopy
import Canon.Lemmas.Surface.CliffordQuarterTurn
import Canon.Lemmas.Surface.DiscTheoremBoundary
import Canon.Lemmas.Surface.TorusType
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Manifold3.Regluing.Sanity
import Canon.Surface.Basic.Sanity
import Canon.Surface.MappingClassRegluing.Sanity
import Canon.Manifold3.Rokhlin.Sanity

/-!
# Tests for `Surface.IsBirmanCraggsHom`

* The identity gives the residue `0`, the 3-sphere being the boundary of the ball; so it does for
  every embedding in the surface of every splitting, of which there is one in every genus.
* A homomorphism is determined by the splitting and the embedding, and its values are residues
  of homology spheres obtained by regluing.
* Every Torelli class of a surface with one boundary circle, in every embedding, reglues the
  sphere to an integral homology sphere; the residues do not depend on the representative, the
  extension or the regluing chosen; a map which extends over a handlebody gives `0`.
* Laws: a homeomorphism of the sphere, a diffeomorphism of the surface and the exchange of the
  handlebodies act on the residues by transport, conjugation and inversion.
* Values on the Clifford torus: the half turn has the residue `0`, the quarter turn, whose
  regluing has infinite first homology, has none.
* A representative has to move the image of the surface within the surface of the splitting and
  is extended by the identity: the exchange of two points has no residue, neither when one of
  them lies off the surface nor when both lie on a surface without isolated points.
* Every closed surface and every surface with one boundary circle embeds in the surface of a
  splitting of the sphere; a closed one is mapped onto it.
* Non-examples: pieces which are no splitting, a map which is no embedding or does not go into
  the surface, a space which is empty, a surface with more boundary circles; regluing empty
  pieces gives no residue.
-/

namespace Surface.BirmanCraggsSanity

open scoped Manifold ContDiff
open Set Topology

/-- The 3-sphere, as the unit sphere of four-space. -/
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)
  {H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The identity gives `0`.**  For any closed pieces which cover the sphere, whatever the map,
the identity mapping class reglues to the 3-sphere, of Rokhlin invariant `0`. -/
theorem isBirmanCraggsValue_one (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hu : H₁ ∪ H₂ = univ) :
    IsBirmanCraggsValue o H₁ H₂ e 1 0 :=
  ⟨1, Homeomorph.refl _, _, inferInstance, inferInstance, inferInstance,
    Manifold.sphereOrientation 3, rfl, fun _ _ h => h, fun _ _ => rfl,
    Manifold3.RegluingSanity.isRegluing_id h₁ h₂ hu, Manifold3.isRokhlinInvariantMod2_sphere⟩

/-- In every genus there is a splitting of the sphere for which the identity gives `0`. -/
theorem exists_isBirmanCraggsValue_one (g : ℕ) :
    ∃ K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsHeegaardSplitting g K₁ K₂ ∧ IsBirmanCraggsValue o K₁ K₂ e 1 0 := by
  obtain ⟨K₁, K₂, h⟩ := Manifold3.exists_isHeegaardSplitting_sphere g
  exact ⟨K₁, K₂, h, isBirmanCraggsValue_one o h.isCompact_fst.isClosed h.isCompact_snd.isClosed
    h.union_eq_univ⟩

/-- The value of a Birman–Craggs homomorphism is every residue which regluing gives. -/
theorem eq_of_isBirmanCraggsValue {g' : ℕ} {β : torelliGroup o →* Multiplicative (ZMod 2)}
    (h : IsBirmanCraggsHom o g' H₁ H₂ e β) {φ : torelliGroup o} {c : ZMod 2}
    (hc : IsBirmanCraggsValue o H₁ H₂ e φ c) : Multiplicative.toAdd (β φ) = c :=
  (h.2 φ c).1 hc

/-- There is at most one homomorphism for a splitting and an embedding. -/
theorem unique {g' g'' : ℕ} {β β' : torelliGroup o →* Multiplicative (ZMod 2)}
    (h : IsBirmanCraggsHom o g' H₁ H₂ e β) (h' : IsBirmanCraggsHom o g'' H₁ H₂ e β') :
    β = β' :=
  MonoidHom.ext fun φ => Multiplicative.toAdd.injective
    (eq_of_isBirmanCraggsValue o h' ((h.2 φ _).2 rfl)).symm

/-- Each value is the Rokhlin invariant of an integral homology sphere obtained by regluing. -/
theorem exists_homologySphere {g' : ℕ} {β : torelliGroup o →* Multiplicative (ZMod 2)}
    (h : IsBirmanCraggsHom o g' H₁ H₂ e β) (φ : torelliGroup o) :
    ∃ (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)) (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      Manifold3.IsRegluing H₁ H₂ ψ N ∧ Manifold3.IsIntegralHomologySphere (𝓡 3) N ∧
        Manifold3.IsRokhlinInvariantMod2 oN (Multiplicative.toAdd (β φ)) := by
  obtain ⟨f, ψ, N, i₁, i₂, i₃, oN, -, -, -, h₁, h₂⟩ := (h.2 φ _).2 rfl
  exact ⟨ψ, N, i₁, i₂, i₃, oN, h₁, h₂.isIntegralHomologySphere, h₂⟩

/-- Regluing empty pieces gives no residue: a homology sphere is not empty. -/
theorem not_isBirmanCraggsValue_empty (φ : Mod o (∅ : Set S)) (c : ZMod 2) :
    ¬ IsBirmanCraggsValue o ∅ ∅ e φ c := by
  rintro ⟨f, ψ, N, i₁, i₂, i₃, oN, -, -, -, hN, hR⟩
  obtain ⟨j⟩ := hN
  obtain ⟨-, hcon, -⟩ := hR
  obtain ⟨p⟩ := hcon.toNonempty
  obtain ⟨a, -⟩ := Quot.exists_rep (j p)
  rcases a with ⟨_, hx⟩ | ⟨_, hx⟩ <;> exact hx

/-- So on the circle with empty pieces there is no residue. -/
theorem not_isBirmanCraggsValue_circle :
    (∀ (g' : ℕ) (e : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (β : torelliGroup circleOrientation →* Multiplicative (ZMod 2)),
      ¬ IsBirmanCraggsHom circleOrientation g' ∅ ∅ e β) ∧
    ∀ (e : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c : ZMod 2),
      ¬ IsBirmanCraggsValue circleOrientation ∅ ∅ e 1 c :=
  ⟨fun _ _ _ h => h.1.1.exists_mem_fst_notMem_snd.elim fun _ hx => hx.1,
    fun _ c => not_isBirmanCraggsValue_empty _ 1 c⟩

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- On two points, one carried into the surface of the splitting and one not, the class of the
exchange gives no residue: every representative is the exchange, so none extends over the
surface. -/
theorem not_isBirmanCraggsValue_exchange :
    ∀ [IsManifold (𝓡 0) ∞ (Fin 2)] (o : Manifold.Orientation (𝓡 0) (Fin 2))
      (f₀ : diffeoGroup o (∅ : Set (Fin 2))), (f₀ : Fin 2 ≃ₜ Fin 2) 0 = 1 →
      ∀ (K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (u : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c : ZMod 2),
        u 0 ∈ K₁ ∩ K₂ → u 1 ∉ K₁ ∩ K₂ →
          ¬ IsBirmanCraggsValue o K₁ K₂ u (QuotientGroup.mk f₀) c := by
  intro _ o f₀ hf₀ K₁ K₂ u c h0 h1
  rintro ⟨f, ψ, N, _, _, _, oN, hf, hψ, -, -, -⟩
  obtain ⟨F, -, hs, hF₀, hF₁⟩ := Mod.mk_eq_mk_iff.1 hf
  have hc : Continuous fun t : ℝ => F t 0 :=
    hs.continuous.comp (continuous_id.prodMk continuous_const)
  have e01 : F 0 0 = F 1 0 := (IsPreconnected.subsingleton
    (isPreconnected_range hc)) ⟨0, rfl⟩ ⟨1, rfl⟩
  rw [hF₀, hF₁, hf₀] at e01
  have := (ψ ⟨u 0, h0⟩).2
  rw [hψ ⟨u 0, h0⟩ 0 rfl, e01] at this
  exact h1 this

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- **The identity off the image.**  On two points, both carried into a surface without isolated
points, the class of the exchange gives no residue, not even that of the 3-sphere, which regluing
by the antipodal map would give: the exchange, extended by the identity, is not continuous. -/
theorem not_isBirmanCraggsValue_exchange_on_surface :
    (∀ [IsManifold (𝓡 0) ∞ (Fin 2)] (o : Manifold.Orientation (𝓡 0) (Fin 2)) (g' : ℕ)
      (K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (u : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (β : torelliGroup o →* Multiplicative (ZMod 2)), ¬ IsBirmanCraggsHom o g' K₁ K₂ u β) ∧
    Manifold3.IsRokhlinInvariantMod2 (Manifold.sphereOrientation 3) 0 ∧
    ∀ [IsManifold (𝓡 0) ∞ (Fin 2)] (o : Manifold.Orientation (𝓡 0) (Fin 2))
      (f₀ : diffeoGroup o (∅ : Set (Fin 2))), (f₀ : Fin 2 ≃ₜ Fin 2) 0 = 1 →
      ∀ (K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (u : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c : ZMod 2),
        u 0 ≠ u 1 → u 0 ∈ K₁ ∩ K₂ → (∀ y : ↥(K₁ ∩ K₂), ¬ IsOpen ({y} : Set ↥(K₁ ∩ K₂))) →
          ¬ IsBirmanCraggsValue o K₁ K₂ u (QuotientGroup.mk f₀) c := by
  refine ⟨?_, Manifold3.isRokhlinInvariantMod2_sphere, ?_⟩
  · intro _ o g' K₁ K₂ u β hβ
    obtain ⟨⟨-, -, -, g, n, -, hT⟩, -⟩ := hβ
    have := BasicSanity.connectedSpace_of_isOfType hT
    exact absurd (PreconnectedSpace.trivial_of_discrete (X := Fin 2)) (not_subsingleton _)
  intro _ o f₀ hf₀ K₁ K₂ u c hne h0 hK
  rintro ⟨f, ψ, N, _, _, _, oN, hf, hψ, hid, -, -⟩
  obtain ⟨F, -, hs, hF₀, hF₁⟩ := Mod.mk_eq_mk_iff.1 hf
  have hc : Continuous fun t : ℝ => F t 0 :=
    hs.continuous.comp (continuous_id.prodMk continuous_const)
  have e01 : F 0 0 = F 1 0 := (IsPreconnected.subsingleton
    (isPreconnected_range hc)) ⟨0, rfl⟩ ⟨1, rfl⟩
  rw [hF₀, hF₁, hf₀] at e01
  have hmove : ψ ⟨u 0, h0⟩ ≠ ⟨u 0, h0⟩ := fun h => hne <| by
    have := hψ ⟨u 0, h0⟩ 0 rfl
    rw [h, e01] at this
    exact this
  refine hK ⟨u 0, h0⟩ ?_
  have hopen : IsOpen ({y | ψ y ≠ y} ∩ {y : ↥(K₁ ∩ K₂) |
      (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ u 1}) :=
    (isOpen_ne_fun ψ.continuous continuous_id).inter
      (isOpen_ne_fun continuous_subtype_val continuous_const)
  convert hopen
  ext y
  constructor
  · rintro rfl
    exact ⟨hmove, hne⟩
  · rintro ⟨hy, hy1⟩
    by_contra hy0
    refine hy (hid y ?_)
    rintro ⟨i, hi⟩
    fin_cases i
    · exact hy0 (Subtype.ext hi.symm)
    · exact hy1 hi.symm

/-- Pieces which meet in the whole sphere are no splitting, and have no homomorphism. -/
theorem not_isBirmanCraggsHom_univ (g' : ℕ) (β : torelliGroup o →* Multiplicative (ZMod 2)) :
    ¬ IsBirmanCraggsHom o g' univ univ e β := by
  rintro ⟨⟨h, -⟩, -⟩
  obtain ⟨x, -, hx⟩ := h.exists_mem_fst_notMem_snd
  exact hx (mem_univ x)

/-- A map which is no embedding has no homomorphism. -/
theorem not_isBirmanCraggsHom_of_not_injective (he : ¬ Function.Injective e) (g' : ℕ)
    (β : torelliGroup o →* Multiplicative (ZMod 2)) :
    ¬ IsBirmanCraggsHom o g' H₁ H₂ e β := fun h => he h.1.2.1.injective

/-- A map which leaves the surface of the splitting has no homomorphism. -/
theorem not_isBirmanCraggsHom_of_not_subset (he : ¬ range e ⊆ H₁ ∩ H₂) (g' : ℕ)
    (β : torelliGroup o →* Multiplicative (ZMod 2)) :
    ¬ IsBirmanCraggsHom o g' H₁ H₂ e β := fun h => he h.1.2.2.1

/-- **The source's surfaces occur.**  Every surface of genus `g` which is closed or has one
boundary circle embeds in the surface of a splitting of genus `g` of the sphere. -/
theorem exists_embedding_of_isOfType :
    ∀ (T : Type) [TopologicalSpace T] (g n : ℕ), IsOfType T g n 0 → n ≤ 1 →
      ∃ (K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (u : T → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsBirmanCraggsEmbedding g K₁ K₂ u := by
  intro T _ g n hT hn
  obtain ⟨K₁, K₂, h⟩ := Manifold3.exists_isHeegaardSplitting_sphere g
  obtain ⟨D, P, -, -, -, -, ⟨a⟩⟩ := id hT
  obtain ⟨b⟩ := h.nonempty_homeomorph_inter_standard
  refine ⟨K₁, K₂, fun x => (b.symm (a x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), h,
    IsEmbedding.subtypeVal.comp
      (b.symm.isEmbedding.comp (IsEmbedding.subtypeVal.comp a.isEmbedding)),
    ?_, g, n, hn, hT⟩
  rintro _ ⟨x, rfl⟩
  exact (b.symm (a x)).2

/-- **A closed surface is the Heegaard surface.**  An embedding of a closed surface in the
surface of a splitting is onto it, so nothing is left to extend over. -/
theorem range_eq_of_closed {T : Type*} [TopologicalSpace T] {g g' : ℕ}
    {u : T → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsBirmanCraggsEmbedding g' H₁ H₂ u) (hT : IsOfType T g 0 0) :
    range u = H₁ ∩ H₂ := by
  obtain ⟨hs, hu, hr, -⟩ := h
  obtain ⟨a⟩ := hT.nonempty_homeomorph_standard
  obtain ⟨b⟩ := hs.nonempty_homeomorph_inter_standard
  let v : standard g → standard g' := fun x => b ⟨u (a.symm x), hr (mem_range_self _)⟩
  have hv : IsEmbedding v := b.isEmbedding.comp ((hu.comp a.symm.isEmbedding).codRestrict _ _)
  have hM : ∀ k, ∀ x : standard k, IsPlanarAt x := fun k x => StandardModel.exists_chart k x
  have hvo := isOpenEmbedding_subtype_val_comp (A := range v) (f := hv.toHomeomorph)
    hv.toHomeomorph.isOpenEmbedding (hM g) (hM g')
  have : ConnectedSpace (standard g') :=
    isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier g').isConnected
  have : ConnectedSpace (standard g) :=
    isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier g).isConnected
  have : CompactSpace (standard g) :=
    isCompact_iff_compactSpace.1 (BasicSanity.isCompact_standard g)
  have huniv : range v = univ := IsClopen.eq_univ
    ⟨(isCompact_range hv.continuous).isClosed, hvo.isOpen_range⟩ (range_nonempty v)
  refine hr.antisymm fun y hy => ?_
  obtain ⟨x, hx⟩ : b ⟨y, hy⟩ ∈ range v := huniv ▸ mem_univ _
  exact ⟨a.symm x, congrArg Subtype.val (b.injective hx)⟩

/-- A surface with two or more boundary circles is none of the source's. -/
theorem not_isBirmanCraggsEmbedding_of_two_le :
    (∀ (T : Type) [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
      [IsManifold (𝓡∂ 2) ∞ T] (o : Manifold.Orientation (𝓡∂ 2) T) (g n g' : ℕ)
      (K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (u : T → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (β : torelliGroup o →* Multiplicative (ZMod 2)),
      IsOfType T g n 0 → 2 ≤ n → ¬ IsBirmanCraggsHom o g' K₁ K₂ u β) ∧
    ∀ (T : Type) [TopologicalSpace T] (g n g' : ℕ)
      (K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (u : T → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsOfType T g n 0 → 2 ≤ n → ¬ IsBirmanCraggsEmbedding g' K₁ K₂ u := by
  constructor
  · rintro T _ _ _ o g n g' K₁ K₂ u β hT hn ⟨⟨-, -, -, g₁, n₁, hn₁, h₁⟩, -⟩
    have := hT.boundaryCount_unique h₁
    omega
  rintro T _ g n g' K₁ K₂ u hT hn ⟨-, -, -, g₁, n₁, hn₁, h₁⟩
  have := hT.boundaryCount_unique h₁
  omega

/-- A constant map of a surface is no embedding of it. -/
theorem not_isBirmanCraggsEmbedding_const :
    (∀ [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (standard 0)] [IsManifold (𝓡 2) ∞ (standard 0)]
      (o : Manifold.Orientation (𝓡 2) (standard 0)) (g' : ℕ)
      (K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (p : Metric.sphere
        (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (β : torelliGroup o →* Multiplicative (ZMod 2)),
      ¬ IsBirmanCraggsHom o g' K₁ K₂ (fun _ => p) β) ∧
    ∀ (g' : ℕ) (K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ¬ IsBirmanCraggsEmbedding g' K₁ K₂ fun _ : standard 0 => p := by
  suffices he : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ¬ IsEmbedding fun _ : standard 0 => p from
    ⟨fun _ _ _ _ _ _ h => he _ h.1.2.1, fun _ _ _ _ h => he _ h.2.1⟩
  intro p he
  have hmem : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → v ∈ standard 0 := fun v hv => by
    rw [standard_zero_eq_sphere]
    simpa using hv
  have h := congrArg (fun x : standard 0 => (x : EuclideanSpace ℝ (Fin 3)) 0) (he.injective
    (a₁ := ⟨EuclideanSpace.single 0 1, hmem _ (by simp)⟩)
    (a₂ := ⟨EuclideanSpace.single 1 1, hmem _ (by simp)⟩) rfl)
  simp at h

/-- The empty space has no embedding of the kind asked for. -/
theorem not_isBirmanCraggsEmbedding_empty :
    (∀ [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Empty] [IsManifold (𝓡 2) ∞ Empty]
      (o : Manifold.Orientation (𝓡 2) Empty) (g' : ℕ)
      (K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (u : Empty → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (β : torelliGroup o →* Multiplicative (ZMod 2)), ¬ IsBirmanCraggsHom o g' K₁ K₂ u β) ∧
    ∀ (g' : ℕ) (K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (u : Empty → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ¬ IsBirmanCraggsEmbedding g' K₁ K₂ u := by
  constructor
  · intro _ _ o g' K₁ K₂ u β hβ
    obtain ⟨⟨-, -, -, g, n, -, h⟩, -⟩ := hβ
    obtain ⟨x⟩ := (BasicSanity.connectedSpace_of_isOfType h).toNonempty
    exact x.elim
  rintro g' K₁ K₂ u ⟨-, -, -, g, n, -, h⟩
  obtain ⟨x⟩ := (BasicSanity.connectedSpace_of_isOfType h).toNonempty
  exact x.elim

/-- A regluing of a Heegaard splitting is locally homeomorphic to space. -/
theorem exists_chartedSpace_of_isRegluing {g : ℕ} (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} {N : Type} [TopologicalSpace N] [T2Space N]
    (hN : Manifold3.IsRegluing H₁ H₂ ψ N) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) := by
  obtain ⟨j₁, j₂, h₁, h₂, hcov, hmeet, hglue⟩ :=
    hN.exists_isClosedEmbedding h.isCompact_fst.isClosed h.isCompact_snd.isClosed
  choose φ hφ using
    (StableMappingClass.BirmanCraggs.isHeegaardSplitting_of_isRegluing h h₁ h₂ hcov hmeet
      hglue).exists_chart
  exact ⟨{ atlas := range φ, chartAt := φ, mem_chart_source := hφ,
           chart_mem_atlas := mem_range_self }⟩

section OneBoundary

variable {T : Type} [TopologicalSpace T] [T2Space T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) ∞ T] (oT : Manifold.Orientation (𝓡∂ 2) T) {g g' : ℕ} {u : T → S3}

/-- **A Torelli class reglues the sphere to an integral homology sphere.**  For every embedding of
a surface with one boundary circle in the surface of a splitting of the sphere, every class of
the Torelli group has a representative which extends by the identity, and the regluing by the
extension is a closed topological 3-manifold with vanishing first homology. -/
theorem exists_regluing_homologySphere (hT : IsOfType T g 1 0)
    (h : IsBirmanCraggsEmbedding g' H₁ H₂ u) (φ : torelliGroup oT) :
    ∃ (f : diffeoGroup oT (∅ : Set T)) (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)) (N : Type)
      (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N),
      (QuotientGroup.mk f : Mod oT (∅ : Set T)) = φ ∧
      (∀ y : ↥(H₁ ∩ H₂), ∀ x : T, (y : S3) = u x → (ψ y : S3) = u ((f : T ≃ₜ T) x)) ∧
      (∀ y : ↥(H₁ ∩ H₂), (y : S3) ∉ range u → ψ y = y) ∧
      Manifold3.IsRegluing H₁ H₂ ψ N ∧ Manifold3.IsIntegralHomologySphere (𝓡 3) N := by
  obtain ⟨hs, hu, hr, -⟩ := h
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Mod oT (∅ : Set T))
  have hfT : (QuotientGroup.mk f : Mod oT (∅ : Set T)) ∈ torelliGroup oT := hf.symm ▸ φ.2
  obtain ⟨ψ, hψe, hψo⟩ := StableMappingClass.BirmanCraggs.exists_extension oT hT hs hu hr f
  obtain ⟨N, tN, hT2, hcpt, hN⟩ := StableMappingClass.BirmanCraggs.exists_isRegluing
    hs.isCompact_fst.isClosed hs.isCompact_snd.isClosed ψ
  obtain ⟨cs⟩ := exists_chartedSpace_of_isRegluing hs hN
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨y₀, hy₀, hψ⟩ :=
    StableMappingClass.BirmanCraggs.exists_fixed_forall_hom_eq oT hT hs hu hr hfT hψe hψo
  obtain ⟨n₀, hpc, hone⟩ :=
    StableMappingClass.BirmanCraggs.exists_forall_hom_eq_one hs hN hy₀ hψ
  have hsub : Subsingleton (Abelianization (FundamentalGroup N n₀)) :=
    ⟨fun a b => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      exact (DFunLike.congr_fun (hone _ Abelianization.of) a).trans
        (DFunLike.congr_fun (hone _ Abelianization.of) b).symm⟩
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  exact ⟨f, ψ, N, tN, cs, hf, hψe, hψo, hN,
    finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance, inferInstance,
    (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv n₀).2 hsub⟩

omit [T2Space T] in
/-- **The choices are harmless.**  Whatever representative, extension and regluing `N` are taken,
the residues of the class are the Rokhlin invariants of the smooth oriented manifolds
homeomorphic to `N`.  So the class has one residue as soon as the Rokhlin invariant of a homology
sphere depends only on its homeomorphism type. -/
theorem isBirmanCraggsValue_iff_of_isRegluing (hT : IsOfType T g 1 0)
    (h : IsBirmanCraggsEmbedding g' H₁ H₂ u) {f : diffeoGroup oT (∅ : Set T)}
    {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} {N : Type} [TopologicalSpace N]
    (hψe : ∀ y : ↥(H₁ ∩ H₂), ∀ x : T, (y : S3) = u x → (ψ y : S3) = u ((f : T ≃ₜ T) x))
    (hψo : ∀ y : ↥(H₁ ∩ H₂), (y : S3) ∉ range u → ψ y = y)
    (hN : Manifold3.IsRegluing H₁ H₂ ψ N) (c : ZMod 2) :
    IsBirmanCraggsValue oT H₁ H₂ u (QuotientGroup.mk f) c ↔
      ∃ (N' : Type) (_ : TopologicalSpace N') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N')
        (_ : IsManifold (𝓡 3) ∞ N') (oN : Manifold.Orientation (𝓡 3) N'),
        Nonempty (N ≃ₜ N') ∧ Manifold3.IsRokhlinInvariantMod2 oN c := by
  obtain ⟨hs, hu, hr, -⟩ := h
  constructor
  · rintro ⟨f', ψ', N', i₁, i₂, i₃, oN, hf, hψe', hψo', hN', hc⟩
    exact ⟨N', i₁, i₂, i₃, oN, StableMappingClass.BirmanCraggs.exists_homeomorph_of_mk_eq oT hT
      hs hu hr hf.symm hψe hψo hψe' hψo' hN hN', hc⟩
  · rintro ⟨N', i₁, i₂, i₃, oN, ⟨Φ⟩, hc⟩
    exact ⟨f, ψ, N', i₁, i₂, i₃, oN, rfl, hψe, hψo,
      Manifold3.RegluingSanity.isRegluing_of_homeomorph hN Φ, hc⟩

omit [T2Space T] in
/-- A value of the homomorphism is read on any regluing of any representative. -/
theorem isBirmanCraggsHom_iff_of_regluing (hT : IsOfType T g 1 0)
    (h : IsBirmanCraggsEmbedding g' H₁ H₂ u) (β : torelliGroup oT →* Multiplicative (ZMod 2)) :
    IsBirmanCraggsHom oT g' H₁ H₂ u β ↔
      ∀ (φ : torelliGroup oT) (f : diffeoGroup oT (∅ : Set T))
        (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)) (N : Type) [TopologicalSpace N],
        (QuotientGroup.mk f : Mod oT (∅ : Set T)) = φ →
        (∀ y : ↥(H₁ ∩ H₂), ∀ x : T, (y : S3) = u x → (ψ y : S3) = u ((f : T ≃ₜ T) x)) →
        (∀ y : ↥(H₁ ∩ H₂), (y : S3) ∉ range u → ψ y = y) →
        Manifold3.IsRegluing H₁ H₂ ψ N → ∀ c,
        ((∃ (N' : Type) (_ : TopologicalSpace N')
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N') (_ : IsManifold (𝓡 3) ∞ N')
          (oN : Manifold.Orientation (𝓡 3) N'),
          Nonempty (N ≃ₜ N') ∧ Manifold3.IsRokhlinInvariantMod2 oN c) ↔
            Multiplicative.toAdd (β φ) = c) := by
  constructor
  · intro hβ φ f ψ N _ hf hψe hψo hN c
    rw [← hβ.2 φ c, ← hf]
    exact (isBirmanCraggsValue_iff_of_isRegluing oT hT h hψe hψo hN c).symm
  · intro hall
    refine ⟨h, fun φ c => ?_⟩
    obtain ⟨hs, hu, hr, -⟩ := id h
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Mod oT (∅ : Set T))
    obtain ⟨ψ, hψe, hψo⟩ := StableMappingClass.BirmanCraggs.exists_extension oT hT hs hu hr f
    obtain ⟨N, tN, -, -, hN⟩ := StableMappingClass.BirmanCraggs.exists_isRegluing
      hs.isCompact_fst.isClosed hs.isCompact_snd.isClosed ψ
    rw [← hall φ f ψ N hf hψe hψo hN c, ← hf]
    exact isBirmanCraggsValue_iff_of_isRegluing oT hT h hψe hψo hN c

end OneBoundary

/-- **The source's surfaces occur, and each gives the whole construction.**  Every closed surface
and every surface with one boundary circle embeds in the surface of a splitting of the sphere of
the same genus.  For one boundary circle each Torelli class then reglues to an integral homology
sphere, and the homomorphism of this embedding is exactly the one that sends a class to the
Rokhlin invariant of the manifold homeomorphic to such a regluing, whatever representative and
extension are taken.  All that is left of the existence of the homomorphism is that the
invariant exists, depends on the space alone and is additive. -/
theorem exists_isBirmanCraggsEmbedding :
    (∀ (T : Type) [TopologicalSpace T] (g n : ℕ), IsOfType T g n 0 → n ≤ 1 →
      ∃ (K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (u : T → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsBirmanCraggsEmbedding g K₁ K₂ u) ∧
    ∀ (T : Type) [TopologicalSpace T] [T2Space T] [ChartedSpace (EuclideanHalfSpace 2) T]
      [IsManifold (𝓡∂ 2) ∞ T] (o : Manifold.Orientation (𝓡∂ 2) T) (g : ℕ), IsOfType T g 1 0 →
      ∃ (K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (u : T → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsHeegaardSplitting g K₁ K₂ ∧ IsEmbedding u ∧ range u ⊆ K₁ ∩ K₂ ∧
        (∀ φ : torelliGroup o, ∃ (f : diffeoGroup o (∅ : Set T))
          (ψ : ↥(K₁ ∩ K₂) ≃ₜ ↥(K₁ ∩ K₂)) (N : Type) (_ : TopologicalSpace N)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N),
          (QuotientGroup.mk f : Mod o (∅ : Set T)) = φ ∧
          (∀ y : ↥(K₁ ∩ K₂), ∀ x : T, (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = u x →
            (ψ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = u ((f : T ≃ₜ T) x)) ∧
          (∀ y : ↥(K₁ ∩ K₂),
            (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ range u → ψ y = y) ∧
          Manifold3.IsRegluing K₁ K₂ ψ N ∧ Manifold3.IsIntegralHomologySphere (𝓡 3) N) ∧
        ∀ β : torelliGroup o →* Multiplicative (ZMod 2), IsBirmanCraggsHom o g K₁ K₂ u β ↔
          ∀ (φ : torelliGroup o) (f : diffeoGroup o (∅ : Set T))
            (ψ : ↥(K₁ ∩ K₂) ≃ₜ ↥(K₁ ∩ K₂)) (N : Type) [TopologicalSpace N],
            (QuotientGroup.mk f : Mod o (∅ : Set T)) = φ →
            (∀ y : ↥(K₁ ∩ K₂), ∀ x : T, (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = u x →
              (ψ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = u ((f : T ≃ₜ T) x)) →
            (∀ y : ↥(K₁ ∩ K₂),
              (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ range u → ψ y = y) →
            Manifold3.IsRegluing K₁ K₂ ψ N → ∀ c,
            ((∃ (N' : Type) (_ : TopologicalSpace N')
              (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N') (_ : IsManifold (𝓡 3) ∞ N')
              (oN : Manifold.Orientation (𝓡 3) N'),
              Nonempty (N ≃ₜ N') ∧ Manifold3.IsRokhlinInvariantMod2 oN c) ↔
                Multiplicative.toAdd (β φ) = c) := by
  refine ⟨exists_embedding_of_isOfType, fun T _ _ _ _ o g hT => ?_⟩
  obtain ⟨K₁, K₂, u, h⟩ := exists_embedding_of_isOfType T g 1 hT le_rfl
  exact ⟨K₁, K₂, u, h.1, h.2.1, h.2.2.1, exists_regluing_homologySphere o hT h,
    isBirmanCraggsHom_iff_of_regluing o hT h⟩

/-- **A map which extends over a handlebody gives `0`.**  If the extension of a representative is
the restriction of a homeomorphism of the second piece, regluing gives back the sphere. -/
theorem isBirmanCraggsValue_zero_of_extends (h₁ : IsClosed H₁) (h₂ : IsClosed H₂)
    (hu : H₁ ∪ H₂ = univ) (f : diffeoGroup o (∅ : Set S)) (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂))
    (hψe : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : S3) = e x → (ψ y : S3) = e ((f : S ≃ₜ S) x))
    (hψo : ∀ y : ↥(H₁ ∩ H₂), (y : S3) ∉ range e → ψ y = y)
    (T : ↥H₂ ≃ₜ ↥H₂) (hT : ∀ x : ↥(H₁ ∩ H₂), T ⟨x, x.2.2⟩ = ⟨ψ x, (ψ x).2.2⟩) :
    IsBirmanCraggsValue o H₁ H₂ e (QuotientGroup.mk f) 0 := by
  have hid := Manifold3.RegluingSanity.isRegluing_id h₁ h₂ hu
  obtain ⟨N, tN, -, -, hN⟩ := StableMappingClass.BirmanCraggs.exists_isRegluing h₁ h₂ ψ
  obtain ⟨Φ⟩ := StableMappingClass.BirmanCraggs.exists_homeomorph_of_isRegluing
    (ψ' := ⇑ψ) hid hN T hT
  exact ⟨f, ψ, _, inferInstance, inferInstance, inferInstance, Manifold.sphereOrientation 3, rfl,
    hψe, hψo, Manifold3.RegluingSanity.isRegluing_of_homeomorph hN Φ.symm,
    Manifold3.isRokhlinInvariantMod2_sphere⟩

/-- A homeomorphism of the sphere carries a regluing to a regluing of the images. -/
theorem exists_isRegluing_image {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} (h₁ : IsClosed H₁)
    (h₂ : IsClosed H₂) (T : S3 ≃ₜ S3) {N : Type} [TopologicalSpace N]
    (hN : Manifold3.IsRegluing H₁ H₂ ψ N) :
    ∃ ψ' : ↥(T '' H₁ ∩ T '' H₂) ≃ₜ ↥(T '' H₁ ∩ T '' H₂),
      (∀ y : ↥(T '' H₁ ∩ T '' H₂), ∃ hy : T.symm y ∈ H₁ ∩ H₂,
        (ψ' y : S3) = T (ψ ⟨T.symm y, hy⟩)) ∧
      Manifold3.IsRegluing (T '' H₁) (T '' H₂) ψ' N := by
  obtain ⟨j₁, j₂, a, b, hcov, hmeet, hglue⟩ := hN.exists_isClosedEmbedding h₁ h₂
  have hK : ∀ x, x ∈ H₁ ∩ H₂ ↔ T x ∈ T '' H₁ ∩ T '' H₂ := fun x => by
    rw [← image_inter T.injective, T.injective.mem_set_image]
  let E : ↥(H₁ ∩ H₂) ≃ₜ ↥(T '' H₁ ∩ T '' H₂) := T.subtype hK
  let E₁ : ↥H₁ ≃ₜ ↥(T '' H₁) := T.subtype fun x => T.injective.mem_set_image.symm
  let E₂ : ↥H₂ ≃ₜ ↥(T '' H₂) := T.subtype fun x => T.injective.mem_set_image.symm
  refine ⟨E.symm.trans (ψ.trans E), fun y => ⟨(E.symm y).2, rfl⟩,
    .of_isClosedEmbedding (a.comp E₁.symm.isClosedEmbedding) (b.comp E₂.symm.isClosedEmbedding)
      (by rw [E₁.symm.surjective.range_comp, E₂.symm.surjective.range_comp, hcov]) ?_ fun y => ?_⟩
  · rw [E₁.symm.surjective.range_comp, E₂.symm.surjective.range_comp, hmeet]
    ext n
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨E₁ x, mem_image_of_mem T hx, congrArg j₁ (E₁.symm_apply_apply x)⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨E₁.symm x, ?_, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hx
      change T.symm x ∈ H₂
      rw [← hzx, T.symm_apply_apply]
      exact hz
  · refine (hglue (E.symm y)).trans (congrArg j₂ ?_)
    apply Subtype.ext
    exact (T.symm_apply_apply _).symm

/-- **Naturality in the splitting.**  A homeomorphism of the sphere carries the residues of a
splitting and an embedding to those of their images. -/
theorem isBirmanCraggsValue_image (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (T : S3 ≃ₜ S3)
    (φ : Mod o (∅ : Set S)) (c : ZMod 2) :
    IsBirmanCraggsValue o (T '' H₁) (T '' H₂) (T ∘ e) φ c ↔
      IsBirmanCraggsValue o H₁ H₂ e φ c := by
  have key : ∀ (T : S3 ≃ₜ S3) (K₁ K₂ : Set S3) (u : S → S3), IsClosed K₁ → IsClosed K₂ →
      IsBirmanCraggsValue o K₁ K₂ u φ c →
        IsBirmanCraggsValue o (T '' K₁) (T '' K₂) (T ∘ u) φ c := by
    rintro T K₁ K₂ u hK₁ hK₂ ⟨f, ψ, N, i₁, i₂, i₃, oN, hf, hψe, hψo, hN, hc⟩
    obtain ⟨ψ', hψ', hN'⟩ := exists_isRegluing_image hK₁ hK₂ T hN
    refine ⟨f, ψ', N, i₁, i₂, i₃, oN, hf, fun y x hyx => ?_, fun y hy => ?_, hN', hc⟩
    · obtain ⟨hy', h⟩ := hψ' y
      rw [h, hψe ⟨T.symm y, hy'⟩ x (T.symm_apply_eq.2 hyx)]
      rfl
    · obtain ⟨hy', h⟩ := hψ' y
      refine Subtype.ext (h.trans ?_)
      rw [hψo ⟨T.symm y, hy'⟩ fun ⟨x, hx⟩ => hy ⟨x, T.symm_apply_eq.1 hx.symm |>.symm⟩]
      exact T.apply_symm_apply _
  refine ⟨fun hv => ?_, key T H₁ H₂ e h₁ h₂⟩
  have hback := key T.symm _ _ _ (T.isClosedMap _ h₁) (T.isClosedMap _ h₂) hv
  simpa [image_image, Function.comp_def] using hback

/-- Exchanging the pieces reglues by the inverse map. -/
theorem exists_isRegluing_exchange {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} (h₁ : IsClosed H₁)
    (h₂ : IsClosed H₂) {N : Type} [TopologicalSpace N] (hN : Manifold3.IsRegluing H₁ H₂ ψ N) :
    ∃ ψ' : ↥(H₂ ∩ H₁) ≃ₜ ↥(H₂ ∩ H₁),
      (∀ y : ↥(H₂ ∩ H₁), (ψ' y : S3) = ψ.symm ⟨y, y.2.symm⟩) ∧
      Manifold3.IsRegluing H₂ H₁ ψ' N := by
  obtain ⟨j₁, j₂, a, b, hcov, hmeet, hglue⟩ := hN.exists_isClosedEmbedding h₁ h₂
  let E : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₂ ∩ H₁) := Homeomorph.setCongr (inter_comm H₁ H₂)
  refine ⟨E.symm.trans (ψ.symm.trans E), fun y => rfl,
    .of_isClosedEmbedding b a (union_comm _ _ ▸ hcov) ?_ fun y => ?_⟩
  · rw [inter_comm, hmeet]
    ext n
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (ψ ⟨x, x.2, hx⟩).2.1, (hglue ⟨x, x.2, hx⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, (ψ.symm ⟨x, hx, x.2⟩).2.2, (hglue (ψ.symm ⟨x, hx, x.2⟩)).trans ?_⟩
      exact congrArg j₂
        (Subtype.ext (show (ψ (ψ.symm ⟨x, hx, x.2⟩) : S3) = x by rw [ψ.apply_symm_apply]))
  · exact ((hglue (ψ.symm ⟨y, y.2.symm⟩)).trans
      (congrArg j₂ (Subtype.ext
        (show (ψ (ψ.symm ⟨y, y.2.symm⟩) : S3) = y by rw [ψ.apply_symm_apply])))).symm

/-- **The direction of regluing.**  Exchanging the two handlebodies turns the residues of a class
into those of its inverse. -/
theorem isBirmanCraggsValue_exchange (he : Function.Injective e) (h₁ : IsClosed H₁)
    (h₂ : IsClosed H₂) (φ : Mod o (∅ : Set S)) (c : ZMod 2) :
    IsBirmanCraggsValue o H₂ H₁ e φ⁻¹ c ↔ IsBirmanCraggsValue o H₁ H₂ e φ c := by
  have key : ∀ (K₁ K₂ : Set S3) (χ : Mod o (∅ : Set S)), IsClosed K₁ → IsClosed K₂ →
      IsBirmanCraggsValue o K₁ K₂ e χ c → IsBirmanCraggsValue o K₂ K₁ e χ⁻¹ c := by
    rintro K₁ K₂ χ hK₁ hK₂ ⟨f, ψ, N, i₁, i₂, i₃, oN, hf, hψe, hψo, hN, hc⟩
    obtain ⟨ψ', hψ', hN'⟩ := exists_isRegluing_exchange hK₁ hK₂ hN
    refine ⟨f⁻¹, ψ', N, i₁, i₂, i₃, oN, by rw [QuotientGroup.mk_inv, hf], fun y x hyx => ?_,
      fun y hy => ?_, hN', hc⟩
    · rw [hψ']
      have hz := congrArg Subtype.val (ψ.apply_symm_apply ⟨y, y.2.symm⟩)
      by_cases hx : (ψ.symm ⟨y, y.2.symm⟩ : S3) ∈ range e
      · obtain ⟨w, hw⟩ := hx
        have hfw : (f : S ≃ₜ S) w = x :=
          he ((hψe _ w hw.symm).symm.trans (hz.trans hyx))
        rw [← hw, ← hfw]
        exact congrArg e ((f : S ≃ₜ S).symm_apply_apply w).symm
      · exfalso
        refine hx ⟨x, ?_⟩
        rw [← hyx]
        exact (hz.symm.trans (congrArg Subtype.val (hψo _ hx)))
    · rw [← Subtype.coe_inj, hψ']
      have := hψo ⟨y, y.2.symm⟩ hy
      rw [ψ.symm_apply_eq.2 this.symm]
  refine ⟨fun hv => ?_, key H₁ H₂ φ h₁ h₂⟩
  simpa using key H₂ H₁ φ⁻¹ h₂ h₁ hv

/-- **Naturality in the embedding.**  Composing the embedding with a diffeomorphism of the surface
conjugates the classes. -/
theorem isBirmanCraggsValue_comp (k f : diffeoGroup o (∅ : Set S)) (c : ZMod 2) :
    IsBirmanCraggsValue o H₁ H₂ (e ∘ (k : S ≃ₜ S)) (QuotientGroup.mk f) c ↔
      IsBirmanCraggsValue o H₁ H₂ e (QuotientGroup.mk (k * f * k⁻¹)) c := by
  constructor
  · rintro ⟨f', ψ, N, i₁, i₂, i₃, oN, hf, hψe, hψo, hN, hc⟩
    refine ⟨k * f' * k⁻¹, ψ, N, i₁, i₂, i₃, oN, ?_, fun y x hyx => ?_,
      fun y hy => hψo y ?_, hN, hc⟩
    · simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hf]
    · refine hψe y ((k : S ≃ₜ S).symm x) ?_
      simpa using hyx
    · rintro ⟨z, hz⟩
      exact hy ⟨_, hz⟩
  · rintro ⟨f', ψ, N, i₁, i₂, i₃, oN, hf, hψe, hψo, hN, hc⟩
    refine ⟨k⁻¹ * f' * k, ψ, N, i₁, i₂, i₃, oN, ?_, fun y x hyx => ?_,
      fun y hy => hψo y ?_, hN, hc⟩
    · simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hf]
      group
    · refine (hψe y _ hyx).trans ?_
      change e _ = e ((k : S ≃ₜ S) ((k : S ≃ₜ S).symm ((f' : S ≃ₜ S) ((k : S ≃ₜ S) x))))
      rw [Homeomorph.apply_symm_apply]
    · rintro ⟨z, hz⟩
      exact hy ⟨(k : S ≃ₜ S).symm z, by simpa using hz⟩

/-- **The homomorphism of the exchanged pieces is the same**, every element of `ℤ/2` being its own
inverse. -/
theorem isBirmanCraggsHom_exchange {g' : ℕ} {β : torelliGroup o →* Multiplicative (ZMod 2)}
    (h : IsBirmanCraggsHom o g' H₁ H₂ e β) : IsBirmanCraggsHom o g' H₂ H₁ e β := by
  obtain ⟨⟨hs, he, hr, hT⟩, hv⟩ := h
  refine ⟨⟨hs.symm, he, inter_comm H₁ H₂ ▸ hr, hT⟩, fun φ c => ?_⟩
  have h' := isBirmanCraggsValue_exchange (H₁ := H₁) (H₂ := H₂) o he.injective
    hs.isCompact_fst.isClosed hs.isCompact_snd.isClosed (φ⁻¹ : torelliGroup o) c
  rw [Subgroup.coe_inv, inv_inv] at h'
  rw [h']
  refine (hv φ⁻¹ c).trans ?_
  rw [map_inv, toAdd_inv, ZMod.neg_eq_self_mod_two]

/-- A homeomorphism of the sphere carries the homomorphism to that of the images. -/
theorem isBirmanCraggsHom_image {g' : ℕ} {β : torelliGroup o →* Multiplicative (ZMod 2)}
    (h : IsBirmanCraggsHom o g' H₁ H₂ e β) (T : S3 ≃ₜ S3) :
    IsBirmanCraggsHom o g' (T '' H₁) (T '' H₂) (T ∘ e) β := by
  obtain ⟨⟨hs, he, hr, hT⟩, hv⟩ := h
  refine ⟨⟨hs.image T, T.isEmbedding.comp he, ?_, hT⟩, fun φ c => ?_⟩
  · rw [range_comp, ← image_inter T.injective]
    exact image_mono hr
  · exact (isBirmanCraggsValue_image o hs.isCompact_fst.isClosed hs.isCompact_snd.isClosed
      T φ c).trans (hv φ c)

/-- **Value `0`.**  The homomorphism vanishes on a class with a representative whose extension
extends over the second handlebody. -/
theorem isBirmanCraggsHom_apply_eq_one_of_extends {g' : ℕ}
    {β : torelliGroup o →* Multiplicative (ZMod 2)} (h : IsBirmanCraggsHom o g' H₁ H₂ e β)
    {φ : torelliGroup o} (f : diffeoGroup o (∅ : Set S))
    (hf : (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ) (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂))
    (hψe : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : S3) = e x → (ψ y : S3) = e ((f : S ≃ₜ S) x))
    (hψo : ∀ y : ↥(H₁ ∩ H₂), (y : S3) ∉ range e → ψ y = y)
    (T : ↥H₂ ≃ₜ ↥H₂) (hT : ∀ x : ↥(H₁ ∩ H₂), T ⟨x, x.2.2⟩ = ⟨ψ x, (ψ x).2.2⟩) :
    β φ = 1 := by
  have hs := h.1.1
  have h0 := isBirmanCraggsValue_zero_of_extends o hs.isCompact_fst.isClosed
    hs.isCompact_snd.isClosed hs.union_eq_univ f ψ hψe hψo T hT
  rw [hf] at h0
  exact Multiplicative.toAdd.injective ((eq_of_isBirmanCraggsValue o h h0).trans toAdd_one.symm)

/-- **The manifold of a mapping class.**  The homomorphism takes on a class the Rokhlin invariant
of its manifold `M_φ` in the sense of `Surface.IsMappingClassRegluing`. -/
theorem eq_of_isMappingClassRegluing {g' : ℕ} {β : torelliGroup o →* Multiplicative (ZMod 2)}
    (h : IsBirmanCraggsHom o g' H₁ H₂ e β) {o₃ : Manifold.Orientation (𝓡 3) S3}
    {φ : torelliGroup o} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} (hN : IsMappingClassRegluing o o₃ H₁ H₂ e φ oN)
    {c : ZMod 2} (hc : Manifold3.IsRokhlinInvariantMod2 oN c) :
    Multiplicative.toAdd (β φ) = c := by
  obtain ⟨f, ψ, hf, hψe, hψo, hR⟩ := hN.exists_isRegluing
  exact eq_of_isBirmanCraggsValue o h
    ⟨f, ψ, N, inferInstance, inferInstance, inferInstance, oN, hf, hψe, hψo, hR, hc⟩

/-- **Naturality in the embedding, for the homomorphism**: composing the embedding with a
diffeomorphism conjugates it. -/
theorem isBirmanCraggsHom_comp {g' : ℕ} {β : torelliGroup o →* Multiplicative (ZMod 2)}
    (h : IsBirmanCraggsHom o g' H₁ H₂ e β) (k : diffeoGroup o (∅ : Set S)) :
    ∃ β' : torelliGroup o →* Multiplicative (ZMod 2),
      IsBirmanCraggsHom o g' H₁ H₂ (e ∘ (k : S ≃ₜ S)) β' ∧
        ∀ φ φ' : torelliGroup o, (φ' : Mod o (∅ : Set S)) =
          QuotientGroup.mk k * (φ : Mod o (∅ : Set S)) * (QuotientGroup.mk k)⁻¹ → β' φ = β φ' := by
  obtain ⟨⟨hs, he, hr, hT⟩, hv⟩ := h
  have : (torelliGroup o).Normal := (torelliGroup.action o).normal_ker
  let conj : torelliGroup o →* torelliGroup o :=
    (MulAut.conjNormal (H := torelliGroup o) (QuotientGroup.mk k : Mod o (∅ : Set S))).toMonoidHom
  refine ⟨β.comp conj, ⟨⟨hs, he.comp (k : S ≃ₜ S).isEmbedding,
    ((k : S ≃ₜ S).surjective.range_comp e).symm ▸ hr, hT⟩, fun φ c => ?_⟩, fun φ φ' hφ => ?_⟩
  · obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Mod o (∅ : Set S))
    rw [← hf, isBirmanCraggsValue_comp, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, hf]
    exact hv (conj φ) c
  · exact congrArg β (Subtype.ext hφ.symm)

section Clifford

open WRT.Clifford

/-- The Clifford torus is the surface of a splitting of genus one, and a surface of the source's
kind. -/
theorem isBirmanCraggsEmbedding_clifford :
    IsBirmanCraggsEmbedding 1 (upper : Set S3)ᶜ (lower : Set S3)ᶜ
      (fun x : Circle × Circle => bicollar (x, 0)) :=
  ⟨WRT.Clifford.isHeegaardSplitting,
    ((contMDiff_bicollar.continuous.comp (by fun_prop)).isClosedEmbedding
      fun a b h => (Prod.ext_iff.1 (injective_bicollar h)).1).isEmbedding,
    range_bicollar_zero.subset, 1, 0, zero_le_one, isOfType_torus⟩

/-- The two closed solid tori cover the sphere. -/
theorem union_compl_clifford : (upper : Set S3)ᶜ ∪ (lower : Set S3)ᶜ = univ := by
  rw [← compl_inter, inter_comm]
  exact compl_univ_iff.2 disjoint_lower_upper.inter_eq

/-- The class of `(z, w) ↦ (z⁻¹, w⁻¹)` is not trivial and has the residue `0`: conjugation of both
coordinates extends it over both solid tori. -/
theorem isBirmanCraggsValue_clifford_halfTurn
    (o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (f : diffeoGroup o₂ (∅ : Set (Circle × Circle)))
    (hf : ∀ z w : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (z⁻¹, w⁻¹)) :
    IsBirmanCraggsValue o₂ (upper : Set S3)ᶜ (lower : Set S3)ᶜ
      (fun x : Circle × Circle => bicollar (x, 0))
      (QuotientGroup.mk f) 0 := by
  have h1 : ∀ x : S3, x ∈ (upper : Set S3)ᶜ ↔ sphereConjugation x ∈ (upper : Set S3)ᶜ := fun x => by
    simp [(sphereConjugation_mem_iff x).2]
  have h2 : ∀ x : S3, x ∈ (lower : Set S3)ᶜ ↔ sphereConjugation x ∈ (lower : Set S3)ᶜ := fun x => by
    simp [(sphereConjugation_mem_iff x).1]
  refine isBirmanCraggsValue_zero_of_extends o₂ upper.2.isClosed_compl lower.2.isClosed_compl
    union_compl_clifford f
    (sphereConjugation.subtype fun x => and_congr (h1 x) (h2 x)) ?_
    (fun y hy => absurd (range_bicollar_zero.symm.subset y.2) hy) (sphereConjugation.subtype h2)
    fun x => rfl
  rintro y ⟨z, w⟩ hy
  change sphereConjugation (y : S3) = _
  rw [hy, sphereConjugation_bicollar, hf]

/-- The argument of a complex number which is not zero, on the circle. -/
private noncomputable def angle (a : {a : ℂ // a ≠ 0}) : Circle :=
  ⟨a.1 / ‖a.1‖, mem_sphere_zero_iff_norm.2 (by simp [a.2])⟩

private theorem angle_mul {r : ℝ} (hr : 0 < r) (u : Circle) (h : (r : ℂ) * u ≠ 0) :
    angle ⟨(r : ℂ) * u, h⟩ = u := by
  ext
  simp [angle, Circle.norm_coe, abs_of_pos hr, hr.ne']

/-- The quarter turn of the Clifford torus has no residue, as its regluing has a loop of infinite
order in homology. -/
theorem no_residue (o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (f : diffeoGroup o₂ (∅ : Set (Circle × Circle)))
    (hf : ∀ z w : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (w⁻¹, z)) (c : ZMod 2) :
    ¬ IsBirmanCraggsValue o₂ (upper : Set S3)ᶜ (lower : Set S3)ᶜ
      (fun x : Circle × Circle => bicollar (x, 0)) (QuotientGroup.mk f) c := by
  rintro ⟨f', ψ', N, i₁, i₂, i₃, oN, hff, hψe, -, hN, hR⟩
  have hM := hR.isIntegralHomologySphere
  have := hM.2.1
  have := hM.2.2.2.2.1
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨-, he, -, -⟩ := isBirmanCraggsEmbedding_clifford
  let e' := he.toHomeomorph.trans (Homeomorph.setCongr range_bicollar_zero)
  let ψ := e'.symm.trans ((f : Circle × Circle ≃ₜ Circle × Circle).trans e')
  have hval : ∀ x, (e' x : S3) = bicollar (x, 0) := fun x => rfl
  -- every representative gives the same space
  obtain ⟨F, -, hs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 hff
  obtain ⟨N₀, t₀, -, -, hN₀⟩ := StableMappingClass.BirmanCraggs.exists_isRegluing
    (M := S3) upper.2.isClosed_compl lower.2.isClosed_compl ψ
  have hFc : Continuous fun p : unitInterval × ↥((upper : Set S3)ᶜ ∩ (lower : Set S3)ᶜ) =>
      e' (F (p.1 : ℝ) (e'.symm p.2)) :=
    e'.continuous.comp (hs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (e'.symm.continuous.comp continuous_snd)))
  obtain ⟨Φ⟩ := Manifold3.IsRegluing.nonempty_homeomorph_of_isotopic isTwoSidedSplitting_clifford
    (ψ := ψ') (ψ' := ψ) ⟨_, hFc⟩
    (fun t => e'.bijective.comp ((F (t : ℝ)).bijective.comp e'.symm.bijective))
    (fun x => by
      obtain ⟨p, rfl⟩ := e'.surjective x
      refine Subtype.ext ?_
      simp [h0, hψe _ p (hval p), hval])
    (fun x => by simp [h1, ψ]) hN hN₀
  obtain ⟨G₀⟩ := hN₀
  let g := Φ.trans G₀
  have hc₁ : ∀ x : ↥(upper : Set S3)ᶜ, coord₁ (x.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun x => by
    refine (normSq₁_pos_iff _).1 ?_
    have h1 := normSq_add x.1
    have h2 := mt (mem_upper_iff x.1).2 x.2
    linarith [not_lt.1 h2]
  have hc₂ : ∀ x : ↥(lower : Set S3)ᶜ, coord₂ (x.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun x => by
    refine (normSq₂_pos_iff _).1 ?_
    have h2 := mt (mem_lower_iff x.1).2 x.2
    linarith [not_lt.1 h2]
  let u : ↥(upper : Set S3)ᶜ ⊕ ↥(lower : Set S3)ᶜ → Circle :=
    Sum.elim (fun x => angle ⟨_, hc₁ x⟩) fun x => angle ⟨_, hc₂ x⟩
  have ha : Continuous angle :=
    (continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
      fun a => by simp [a.2]).subtype_mk _
  have hu : Continuous u :=
    (ha.comp ((contDiff_coord₁.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)).sumElim
    (ha.comp ((contDiff_coord₂.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  have hw : ∀ x : Circle × Circle,
      u (Sum.inl ⟨e' x, (e' x).2.1⟩) = x.1 ∧ u (Sum.inr ⟨e' x, (e' x).2.2⟩) = x.2 := fun x => by
    have h1 := weight_pos 0
    have h2 := weight_lt_one 0
    constructor
    · simp only [u, Sum.elim_inl, hval, coord₁_bicollar]
      exact angle_mul (Real.sqrt_pos.2 (by linarith)) _ _
    · simp only [u, Sum.elim_inr, hval, coord₂_bicollar]
      exact angle_mul (Real.sqrt_pos.2 h1) _ _
  let p : C(N, Circle) := ⟨Quot.lift u (by
    rintro _ _ ⟨x, rfl, rfl⟩
    obtain ⟨⟨z, w⟩, rfl⟩ := e'.surjective x
    rw [(hw _).1]
    exact ((congrArg (fun y => u (Sum.inr ⟨y.1, y.2.2⟩))
      (show ψ (e' (z, w)) = e' (w⁻¹, z) by simp [ψ, hf])).trans (hw _).2).symm) ∘ g,
    (continuous_quot_lift _ hu).comp g.continuous⟩
  let γ : C(ℝ, N) := ⟨fun t => g.symm (Quot.mk _
      (Sum.inl ⟨e' (Circle.exp t, 1), (e' (Circle.exp t, 1)).2.1⟩)),
    g.symm.continuous.comp (continuous_quot_mk.comp (continuous_inl.comp
      ((continuous_subtype_val.comp (e'.continuous.comp
        (Circle.exp.continuous.prodMk continuous_const))).subtype_mk _)))⟩
  have hpγ : ∀ t, p (γ t) = Circle.exp t := fun t => by
    simp only [p, γ, ContinuousMap.coe_mk, Function.comp_apply, Homeomorph.apply_symm_apply]
    exact (hw _).1
  have htop := (Manifold3.isIntegralHomologySphere_euclidean_iff.1 hM).2.2.2 (γ 0)
  have hrange : (FundamentalGroup.map p (γ 0)).range ≤ ⊥ := by
    rw [MonoidHom.range_eq_map, ← htop, commutator_def, Subgroup.map_commutator,
      Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact FundamentalGroup.mul_comm_of_isTopologicalGroup _ a b
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le
    (f := p) (a₀ := γ 0) (e₀ := (0 : ℝ)) (hpγ 0).symm (hrange.trans bot_le)
  have hGγ : G ∘ γ = id := Circle.isCoveringMap_exp.eq_of_comp_eq (G.continuous.comp γ.continuous)
    continuous_id (funext fun t => (congrFun hG (γ t)).trans (hpγ t)) 0 hG0
  have hloop : γ (2 * Real.pi) = γ 0 := by simp [γ]
  have := congrFun hGγ (2 * Real.pi)
  rw [Function.comp_apply, hloop, hG0] at this
  simp [Real.pi_ne_zero] at this

/-- **The class matters.**  The quarter turn `(z, w) ↦ (w⁻¹, z)` of the Clifford torus is a
diffeomorphism, regluing by the identity gives the sphere, of residue `0`, and yet the class of
the quarter turn, which is not in the Torelli group, has no residue at all: its regluing has
infinite first homology, so is no homology sphere. -/
theorem not_isBirmanCraggsValue_quarterTurn :
    (∀ (o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (g' : ℕ)
      (β : torelliGroup o₂ →* Multiplicative (ZMod 2)),
      IsBirmanCraggsHom o₂ g' (upper : Set S3)ᶜ (lower : Set S3)ᶜ
        (fun x : Circle × Circle => bicollar (x, 0)) β →
      ∀ f : diffeoGroup o₂ (∅ : Set (Circle × Circle)),
        (∀ z w : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (w⁻¹, z)) →
        (QuotientGroup.mk f : Mod o₂ (∅ : Set (Circle × Circle))) ∉ torelliGroup o₂) ∧
    (Manifold3.IsRokhlinInvariantMod2 (Manifold.sphereOrientation 3) 0 ∧
      Manifold3.IsRegluing (upper : Set S3)ᶜ (lower : Set S3)ᶜ id S3 ∧
      ∃ f : diffeoGroup torusOrientation (∅ : Set (Circle × Circle)),
        ∀ z w : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (w⁻¹, z)) ∧
    ∀ (o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
      (f : diffeoGroup o₂ (∅ : Set (Circle × Circle))),
      (∀ z w : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (w⁻¹, z)) →
      ∀ c : ZMod 2, ¬ IsBirmanCraggsValue o₂ (upper : Set S3)ᶜ (lower : Set S3)ᶜ
        (fun x : Circle × Circle => bicollar (x, 0)) (QuotientGroup.mk f) c := by
  refine ⟨fun o₂ g' β hβ f hf hmem => no_residue o₂ f hf _ ((hβ.2 ⟨_, hmem⟩ _).2 rfl), ?_⟩
  obtain ⟨g₀, hg, hgv⟩ := MappingClassGroupSanity.exists_mem_diffeoGroup_torus torusOrientation
    (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num)
  refine ⟨⟨Manifold3.isRokhlinInvariantMod2_sphere,
    Manifold3.RegluingSanity.isRegluing_id upper.2.isClosed_compl lower.2.isClosed_compl
      union_compl_clifford, ⟨g₀, hg⟩, fun z w => by simp [hgv]⟩, ?_⟩
  exact no_residue

end Clifford

end Surface.BirmanCraggsSanity
