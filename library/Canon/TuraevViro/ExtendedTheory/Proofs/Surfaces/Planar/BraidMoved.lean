/-
The functional of a band after the value of an exchange of legs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandRelabelling
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.MovedValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineBand
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.BraidReceived
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.MonotoneArcs

/-!
# Bands of the braiding after the value of the exchange

An exchange of legs, moved to the sloping half twist, has as its value into the surface carried
as it stands in the plane a map which takes the functional of a band along the circles and the
first two arcs to that of the band of the same shape along the circles and the last two arcs, the
states read on the surface of the pair of pants with the legs renamed.  For this the arcs are to
be numbered alike.

## Main results

* `ShortProofs.TuraevViroExtended.orientation_iff_lt`: the signs of darts in a closure by discs.
* `ShortProofs.TuraevViroExtended.IsBraidOrdered.exists_bandFunctional_exchange`: **the bands.**
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Function Set BordismB TuraevViro TuraevViro.Surfaces
open ShortProofs.TuraevViroExtended.Pieces (IsRelabelling)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- Corresponding darts of two closures by discs have one sign when their ends come in one
order. -/
theorem orientation_iff_lt {n n' : ℕ} {κ κ' : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : κ → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
    {P' : Set (Fin 3 → Fin n')} {v' : κ' → Fin n'} (S : DiscClosure K P v)
    (S' : DiscClosure K' P' v') {d : K.Dart} {d' : K'.Dart}
    (h : d'.1.1 < d'.1.2 ↔ d.1.1 < d.1.2) : S.orientation.1 d = S'.orientation.1 d' := by
  have h1 := d.2.1
  have h2 := d'.2.1
  simp only [DiscClosure.orientation, decide_eq_decide]
  rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq]
  simp [h1, h2, h]

variable {W X : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ} {κ : X.carrier → ℂ}
  {κ₀ : Type} [Fintype κ₀] {qm : κ₀ → (circle.sum (circle.sum circle).reverse).carrier}
  {γ : Fin 3 → ℝ → W.bendIn.carrier} {N : ℕ} {hN : 2 < N}
  {U : SurfaceTriangulation false W.bendIn qm}
  {φ : Fin (3 * N) → Fin U.triangulation.numVertices}
  {v : Fin 3 → ℕ → Fin U.triangulation.numVertices} {p : Fin U.triangulation.numVertices → ℂ}

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (Y : κ₀ → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm : Type} [Finite Rm] {ι'' : Type} [Fintype ι''] {Sh : BandShape C Rm ι''} {σ : ι'' → κ₀}
  {j : Rm → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}

open Classical in
/-- **Bands after the value of an exchange of legs.**  The value of the class of `q` into `U''`,
which is `U` carried by the exchange `J` and renumbered, takes the functional of a band along the
circles and the arcs `0`, `1` to that of a band of the same shape along the circles and the arcs
`1`, `2` of `U`, with the discs renamed by `ε`. -/
theorem IsBraidOrdered.exists_bandFunctional_exchange (hord : IsBraidOrdered p hN φ v)
    (h : IsStandardPants W ι) (hκ : X.IsPlanarEmbedding κ) (hr : range κ = pantsAt (1 / 4))
    (hD : D.1 ≠ 0) (hU : U.IsChordFree) (q : CollarDiffeo W.bendIn X.bendIn)
    (L : W.bendIn.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ X.bendIn.carrier)
    (hLo : W.bendIn.orientation.Preserves X.bendIn.orientation L)
    (hL : ∀ x, κ (L x) = slopingHalfTwist (ι x))
    (hfix : ∀ y, L (W.bendIn.outCollar (⟨0, le_rfl⟩, y)) = X.bendIn.outCollar (⟨0, le_rfl⟩, y))
    (G : unitInterval → X.bendIn.carrier → X.bendIn.carrier)
    (hG : Continuous fun z : unitInterval × X.bendIn.carrier => G z.1 z.2)
    (hbij : ∀ t, Bijective (G t)) (h0 : ∀ z, G 0 z = z)
    (hcirc : ∀ t y, G t (X.bendIn.outCollar (⟨0, le_rfl⟩, y)) =
      X.bendIn.outCollar (⟨0, le_rfl⟩, y))
    (h1 : ∀ z, G 1 (q z) = L z)
    (e : κ₀ ≃ Fin 3) (hq : ∀ x, qm x = pantsLoops (e x) 0)
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t))
    (hends : ∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
      γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0))
    (hcut : IsCutThrough U pantsLoops γ N φ v) (hstr : IsStraight U.triangulation p)
    (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![a, b, c] ↔ 0 < area p a b c))
    (halike : ∀ i i' a, a < N → (v i a < v i (a + 1) ↔ v i' a < v i' (a + 1)))
    (hband : IsBandIn Sh U.closure.toMap U.closure.orientation U.closure.base (U.closure.colours Y)
      (spineEdges U φ v {0, 1}) j fun i => Sum.inr (σ i))
    (hs : hband.cutRim.IsCutSphere k C U.closure.orientation U.closure.base) :
    ∃ (J : W.bendIn.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ X.bendIn.carrier)
      (U'' : SurfaceTriangulation false X.bendIn qm)
      (τ : Fin U.triangulation.numVertices ≃ Fin U''.triangulation.numVertices) (ε : κ₀ ≃ κ₀)
      (hrel : IsRelabelling U.closure U''.closure τ ε)
      (f₀ : Fin U.triangulation.numVertices → Fin U.triangulation.numVertices)
      (j₂ : Rm → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart),
      (W.bendIn.orientation.Preserves X.bendIn.orientation J ∧ (∀ x, κ (J x) = ι x) ∧
        ∀ a t, J (W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops a t)) =
          X.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (Equiv.swap 1 2 a) t)) ∧
      ((∀ a, e (ε a) = Equiv.swap 1 2 (e a)) ∧
        (∀ s, s.image τ ∈ U''.triangulation.faces ↔ s ∈ U.triangulation.faces) ∧
        ∀ (y : U.triangulation.complex.stdRealization)
          (y' : U''.triangulation.complex.stdRealization),
          (∀ u, (y' : Fin U''.triangulation.numVertices → ℝ) (τ u) =
            (y : Fin U.triangulation.numVertices → ℝ) u) →
          U''.triangulation.toHomeomorph y' = J (U.triangulation.toHomeomorph y)) ∧
      (∃ φ'' v'', IsCutThrough U'' pantsLoops (fun i => J ∘ γ i) N φ'' v'') ∧
      ((∀ a b, f₀ (φ (finProdFinEquiv (a, b))) = φ (finProdFinEquiv (Equiv.swap 1 2 a, b))) ∧
        (∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ a ≤ N, f₀ (v i a) = v (i + 1) a) ∧
        ∀ b, (j₂ b).1 = (f₀ (j b).1.1, f₀ (j b).1.2)) ∧
      ∃ (h₂ : IsBandIn Sh U.closure.toMap U.closure.orientation U.closure.base
          (U.closure.colours (Y ∘ ε)) (spineEdges U φ v {1, 2}) j₂
          fun i => Sum.inr (ε.symm (σ i)))
        (hs₂ : h₂.cutRim.IsCutSphere k C U.closure.orientation U.closure.base),
        ∀ (Wc : TwoBordism W.bendIn X.bendIn),
          TwoBordism.Class.mk Wc = TwoBordism.Class.ofDiffeo q →
          ∀ (K : CobordismTriangulation Wc U U'') gr θ,
            ∀ x ∈ LinearMap.range (U.closure.projector k Y ⟨r.1, r.2.1⟩),
              h₂.bandFunctional hs₂ gr θ r.1 D.1⁻¹
                  ((hrel.relabel k Y ⟨r.1, r.2.1⟩).symm (K.relative.map k Y r D x)) =
                hband.bandFunctional hs gr θ r.1 D.1⁻¹ x := by
  obtain ⟨J, U'', τ, ε, φ'', ρ, ρ'', f, g, hJ, ⟨hrel, hε, hfaces, hpt, hφ''⟩, hcutT, hcut'', hapT,
    hap'', hbijA, hγJ, -, hs'', hfφ, hfv, hgf, hg, hρ, hρ'', hlabφ, hlabv⟩ :=
    hord.exists_receivedSurface h hκ hr L hLo hL hfix e hq hγ hends hcut hstr hP
  have : ConnectedSpace W.bendIn.carrier := h.connectedSpace
  have : PreconnectedSpace X.bendIn.carrier := DenseRange.preconnectedSpace
    L.toHomeomorph.surjective.denseRange L.toHomeomorph.continuous
  have : Nonempty κ₀ := ⟨e.symm 0⟩
  have hap := isApart_braid h hγ hends (by omega : 0 < N) hcut
  obtain ⟨hfull₀, hs₀⟩ := isSphereSpine_braid h e hγ hends hN hcut (A := {0, 1}) (Or.inl rfl)
  obtain ⟨hfull₂, hs₂⟩ := isSphereSpine_braid h e hγ hends hN hcut (A := {1, 2}) (Or.inr rfl)
  have hfull'' : IsFullSpine U''.closure.toMap (range Sum.inl)
      (spineEdges U'' φ'' (fun i a => τ (v i a)) {1, 2}) := hcut''.isFullSpine hap'' hN
  have hg' : IsSpineMap U.closure.toMap (range Sum.inl) (spineEdges U φ v {0, 1})
      U''.closure.toMap (range Sum.inl) (spineEdges U'' φ'' (fun i a => τ (v i a)) {1, 2}) g := by
    rw [show U.closure.toMap = (movedSurface U L hLo hfix).closure.toMap from
      (toMap_copyClosure _ _).symm]
    exact hg
  have hlabel : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ spineEdges U φ v {0, 1} → ρ'' (g d).1.1 = ρ d.1.1 := fun d hd => by
    rw [show (g d).1.1 = f d.1.1 from congrArg Prod.fst (hgf d hd)]
    rcases (hcut.onSpine_iff hap hN _).1 (⟨d, rfl, hd⟩ : OnSpine U.closure.toMap _ d.1.1) with
      ⟨m, hm⟩ | ⟨i, hi, a, -, ha, hm⟩
    · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective m
      rw [← hm, hfφ, hlabφ]
    · rw [hm, hfv i hi a ha.le, hlabv i hi a ha.le]
  have hsame := hcutT.samePoints hcut'' hbijA hγJ hρ.injective hρ''.injective hlabφ hlabv
  obtain ⟨h'', hc'', hval⟩ := exists_bandFunctional_comp_of_isotopic_spine Y r D hD hU
    (hκ.2.1.of_le (by exact_mod_cast le_top)) hκ.1 (bijective_mfderiv_of_isPlanarEmbedding hκ)
    q G hG hbij h0 hcirc hρ hρ'' hfull₀ hs₀ hfull'' hs'' hg' hlabel
    (fun a b a' b' ha hb he z hz hz' => (h1 _).trans (hsame a b a' b' ha hb he z hz hz'))
    hband hs
  let R := hrel.cells
  have hΓ : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (hrel.mapDart d).edge ∈ spineEdges U'' φ'' (fun i a => τ (v i a)) {1, 2} ↔
        d.edge ∈ spineEdges U φ v {1, 2} := fun d => by
    have hpair : ∀ x y, (hrel.mapDart d).1 = (τ x, τ y) ↔ d.1 = (x, y) := fun x y => by
      show (τ d.1.1, τ d.1.2) = (τ x, τ y) ↔ _
      simp [Prod.ext_iff]
    have hφs : ∀ a b, τ (φ (finProdFinEquiv (a, b))) =
        φ'' (finProdFinEquiv (Equiv.swap 1 2 a, b)) :=
      fun a b => by rw [hφ'', Equiv.swap_apply_self]
    rw [edge_mem_spineEdges, edge_mem_spineEdges]
    constructor
    · rintro (⟨a, b, he⟩ | ⟨i, hi, a, ha, he⟩)
      · refine Or.inl ⟨Equiv.swap 1 2 a, b, he.imp (fun e₁ => ?_) fun e₁ => ?_⟩ <;>
        · rw [hφ'', hφ''] at e₁
          exact (hpair _ _).1 e₁
      · exact Or.inr ⟨i, hi, a, ha, he.imp (hpair _ _).1 (hpair _ _).1⟩
    · rintro (⟨a, b, he⟩ | ⟨i, hi, a, ha, he⟩)
      · refine Or.inl ⟨Equiv.swap 1 2 a, b, he.imp (fun e₁ => ?_) fun e₁ => ?_⟩ <;>
        · rw [← hφs, ← hφs]
          exact (hpair _ _).2 e₁
      · exact Or.inr ⟨i, hi, a, ha, he.imp (hpair _ _).2 (hpair _ _).2⟩
  have hΓe : ∀ x, x ∈ spineEdges U φ v {1, 2} ↔
      R.edge x ∈ spineEdges U'' φ'' (fun i a => τ (v i a)) {1, 2} := fun x => by
    obtain ⟨d, rfl⟩ := U.closure.toMap.edge_surjective x
    rw [R.map_edge]
    exact (hΓ d).symm
  -- corresponding steps come in one order
  have hlt : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ spineEdges U φ v {1, 2} →
        ((hrel.mapDart d).1.1 < (hrel.mapDart d).1.2 ↔ d.1.1 < d.1.2) := fun d hd => by
    have key : ∀ x y x₀ y₀, ρ'' (τ x) = ρ x₀ → ρ'' (τ y) = ρ y₀ → (x < y ↔ x₀ < y₀) →
        (τ x < τ y ↔ x < y) ∧ (τ y < τ x ↔ y < x) := fun x y x₀ y₀ hx hy hxy => by
      have e₁ : τ x < τ y ↔ x < y := by rw [← hρ''.lt_iff_lt, hx, hy, hρ.lt_iff_lt, hxy]
      refine ⟨e₁, ?_⟩
      rcases eq_or_ne x y with rfl | hne
      · simp
      · rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, e₁, τ.injective.eq_iff]
    have hloop : ∀ a b b', φ (finProdFinEquiv (a, b)) < φ (finProdFinEquiv (a, b')) ↔ b < b' :=
      fun a b b' => by
        rw [hcut.strictMono.lt_iff_lt, Fin.lt_def, finProdFinEquiv_apply_val,
          finProdFinEquiv_apply_val]
        simp only [Fin.lt_def]
        omega
    show τ d.1.1 < τ d.1.2 ↔ _
    rcases edge_mem_spineEdges.1 hd with ⟨a, b, he⟩ | ⟨i, hi, a, ha, he⟩
    · have hτφ : ∀ b, ρ'' (τ (φ (finProdFinEquiv (a, b)))) =
          ρ (φ (finProdFinEquiv (Equiv.swap 1 2 a, b))) := fun b => by
        rw [← hlabφ, hφ'', Equiv.swap_apply_self]
      have hk := key _ _ _ _ (hτφ b) (hτφ (stepSucc b)) ((hloop _ _ _).trans (hloop _ _ _).symm)
      rcases he with he | he <;> rw [he]
      exacts [hk.1, hk.2]
    · obtain ⟨i₀, hi₀, rfl⟩ := hbijA.surjOn hi
      have hk := key _ _ _ _ (hlabv i₀ hi₀ a ha.le) (hlabv i₀ hi₀ (a + 1) ha)
        (halike _ _ a ha)
      rcases he with he | he <;> rw [he]
      exacts [hk.1, hk.2]
  have hori : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ spineEdges U φ v {1, 2} →
        U.closure.orientation.1 d = U''.closure.orientation.1 (hrel.mapDart d) :=
    fun d hd => orientation_iff_lt _ _ (hlt d hd)
  have hA : ∀ d : U''.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (U.closure.colours (Y ∘ ε) (U.closure.face (hrel.mapDart.symm d)) = none ↔
        U''.closure.colours Y (U''.closure.face d) = none) := fun d => by
    rw [hrel.colours_face Y]
    show U''.closure.colours Y (hrel.mapFaceFun _) = none ↔ _
    rw [hrel.mapFaceFun_face, Equiv.apply_symm_apply]
  have hback : IsSpineMap U''.closure.toMap {f | U''.closure.colours Y f = none}
      (spineEdges U'' φ'' (fun i a => τ (v i a)) {1, 2}) U.closure.toMap
      {f | U.closure.colours (Y ∘ ε) f = none} (spineEdges U φ v {1, 2}) hrel.mapDart.symm := by
    have hrot : ∀ m d, hrel.mapDart.symm (U''.closure.toMap.rot^[m] d) =
        U.closure.toMap.rot^[m] (hrel.mapDart.symm d) := fun m d =>
      (Function.Semiconj.iterate_right (f := hrel.mapDart.symm) (ga := U''.closure.toMap.rot)
        (gb := U.closure.toMap.rot) (fun x => hrel.mapDart.symm_apply_eq.2
          (((hrel.mapDart_rot _).trans (congrArg U''.closure.rot
            (hrel.mapDart.apply_symm_apply x))).symm)) m) d
    have hmem : ∀ d, (hrel.mapDart.symm d).edge ∈ spineEdges U φ v {1, 2} ↔
        d.edge ∈ spineEdges U'' φ'' (fun i a => τ (v i a)) {1, 2} := fun d => by
      rw [← hΓ, Equiv.apply_symm_apply]
    refine ⟨fun d hd => (hmem d).2 hd, fun d d' _ _ he => hrel.mapDart.symm.injective he,
      fun d hd => ⟨hrel.mapDart d, (hΓ d).2 hd, hrel.mapDart.symm_apply_apply d⟩,
      fun d _ => hrel.mapDart.symm_apply_eq.2
        (((hrel.cells.map_flip _).trans (congrArg U''.closure.toMap.flip
          (hrel.mapDart.apply_symm_apply d))).symm),
      fun d _ => hA d, fun d m hd hd' hmin => ⟨m, (hrot _ _).symm, fun l hl he => hmin l hl ?_⟩⟩
    rw [← hrot] at he
    exact (hmem _).1 he
  have h₂ : IsBandIn Sh U.closure.toMap U.closure.orientation U.closure.base
      (U.closure.colours (Y ∘ ε)) (spineEdges U φ v {1, 2}) (hrel.mapDart.symm ∘ g ∘ j)
      fun i => Sum.inr (ε.symm (σ i)) := by
    refine h''.map_spine hback (fun d hd => ?_) (fun d hd => ?_)
      (fun i i' he => hband.disc_injective (congrArg Sum.inr
        (ε.symm.injective (Sum.inr_injective he)))) (fun i => ?_) (fun f hf => ?_) fun i => ?_
    · rcases hfd : U.closure.toMap.face d with t | a
      · rfl
      · exact absurd (hs₂.face_mem d hd) (by rw [hfd]; simp)
    · rw [hori _ (by
        rw [← hΓ, Equiv.apply_symm_apply]
        exact hd), Equiv.apply_symm_apply]
    · show some (Y (ε (ε.symm (σ i)))) = _
      rw [Equiv.apply_symm_apply]
      exact hband.colour_eq i
    · rcases f with t | a
      · exact absurd rfl hf
      · obtain ⟨i, hi⟩ := hband.exists_disc (Sum.inr (ε a)) (Option.some_ne_none _)
        refine ⟨i, congrArg Sum.inr ?_⟩
        rw [Sum.inr_injective hi, Equiv.symm_apply_apply]
    · refine (hrel.mapDart.symm_apply_eq.2 ?_).symm
      refine Eq.trans ?_ (hrel.base_face Y (Sum.inr (ε.symm (σ i))) (Option.some_ne_none _)).symm
      show U''.closure.base.1 (Sum.inr (σ i)) = U''.closure.base.1 (hrel.cells.face _)
      rw [hrel.cells_face_inr, Equiv.apply_symm_apply]
  have hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0 :=
    categoryDim_ne_zero k D.2 hD
  rw [← setOf_colours_eq_none U.closure (Y ∘ ε)] at hs₂
  obtain ⟨b₀⟩ := h₂.cutRim.nonempty_of_spine hs₂
  have hc₂ : h₂.cutRim.IsCutSphere k C U.closure.orientation U.closure.base :=
    hasSphereValue_of_componentEulerChar hdim (.inr b₀)
      (fun d => h₂.cutRim.component_cutMap_eq hs₂ d _)
      (h₂.cutRim.componentEulerChar_cutMap hs₂ _) _ (h₂.cutRim.cutBase U.closure.base).2
  refine ⟨J, U'', τ, ε, hrel, τ.symm ∘ f, hrel.mapDart.symm ∘ g ∘ j, hJ, ⟨hε, hfaces, hpt⟩,
    ⟨φ'', _, hcut''⟩, ⟨fun a b => ?_, fun i hi a ha => ?_, fun b => ?_⟩, h₂, hc₂, fun Wc hW K gr θ x hx => ?_⟩
  · rw [comp_apply, hfφ, hφ'', Equiv.symm_apply_apply]
  · rw [comp_apply, hfv i hi a ha, Equiv.symm_apply_apply]
  · have e₁ := congrArg Subtype.val (hrel.mapDart.apply_symm_apply (g (j b)))
    rw [hgf _ (hband.cutRim.edge_rim b)] at e₁
    refine Prod.ext (τ.injective ?_) (τ.injective ?_)
    · exact (congrArg Prod.fst e₁).trans (τ.apply_symm_apply _).symm
    · exact (congrArg Prod.snd e₁).trans (τ.apply_symm_apply _).symm
  · rw [← hval Wc hW K gr θ x hx]
    have key := IsBandIn.bandFunctional_relabelling ⟨r.1, r.2.1⟩ R (hrel.colours_face Y)
      (hrel.base_face Y) r.2.2.1 hΓe (fun b => hrel.mapDart.apply_symm_apply (g (j b))) hori h₂ h''
      (fun i => (hrel.cells_face_inr _).trans (congrArg Sum.inr (ε.apply_symm_apply _))) hc₂ hc''
      (b₀ := b₀) ((g (j b₀)).2.1) gr θ D.1⁻¹
      ((hrel.relabel k Y ⟨r.1, r.2.1⟩).symm (K.relative.map k Y r D x))
    exact key.symm.trans (congrArg _ ((hrel.relabel k Y ⟨r.1, r.2.1⟩).apply_symm_apply _))

end ShortProofs.TuraevViroExtended
