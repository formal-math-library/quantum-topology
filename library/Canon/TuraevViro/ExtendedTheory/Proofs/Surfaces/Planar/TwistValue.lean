/-
The value of the Dehn twist on a cut annulus.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.MovedValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineSeparates
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BentDiffeo
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Proofs.RangeValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.MovedSpines
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.OrderedArcs
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceSpineMaps
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceTwist

/-!
# The value of the twist on a cut annulus

The Dehn twist of the annulus, moved to the linear twist, carries the straight arc of the twist to
the wound one.  So on a surface cut through both, numbered along the two in one order, the
functional of a band along the wound arc after the value of the twist is that of the band along
the straight one.  When the former is a multiple of the latter, the value is that scalar inverted.

## Main results

* `ShortProofs.TuraevViroExtended.rangeValue_eq_smul_id_of_band`: a value read on one band.
* `ShortProofs.TuraevViroExtended.IsTwistOrdered.rangeValue_eq_smul_id`: the value of the twist.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StringNet
open Function Set BordismB TuraevViro TuraevViro.Surfaces PreAbstractSimplicialComplex
open ShortProofs.TuraevViro (bendTwo rangeValue coe_rangeValue)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open TwoBordism (Class)

variable {k₀ : Type w} [Field k₀] [IsAlgClosed k₀] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k₀ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k₀ C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k₀ C]
  (r : {r : SimpleClass C → k₀ // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k₀ i) = r i) ∧ r (SimpleClass.unit k₀ C) = 1})
  (D : {D : k₀ // TensorCat.IsGlobalDimension k₀ C D})
  {S : BordismB circle circle} {f : circle.carrier → circle.carrier}
  {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}
  {κ : Type} [Fintype κ] {q : κ → (circle.sum circle.reverse).carrier}
  {γ : Fin 2 → ℝ → S.bendIn.carrier} {N : ℕ} {hN : 2 < N}
  {U : SurfaceTriangulation false S.bendIn q} {φ : Fin (2 * N) → Fin U.triangulation.numVertices}
  {v : Fin 2 → ℕ → Fin U.triangulation.numVertices}
  {p : Fin U.triangulation.numVertices → ℂ}

open Classical in
/-- **A value read on one band.**  If the functionals of a band along a spine of a sphere are
multiplied by `s`, the value is `s`. -/
theorem rangeValue_eq_smul_id_of_band (hD : D.1 ≠ 0) {ι : Type} [Fintype ι]
    {M : BordismB.ClosedOrientedManifold 1}
    {S₀ : BordismB (BordismB.ClosedOrientedManifold.empty 1) M} {p₀ : ι → M.carrier}
    {T : SurfaceTriangulation false S₀ p₀} {W : TwoBordism S₀ S₀}
    (K : CobordismTriangulation W T T) {Y : ι → Center C}
    {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hf : IsFullSpine T.closure.toMap (range Sum.inl) Γ)
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl) Γ)
    {Rm : Type} [Finite Rm] {Sh : BandShape C Rm ι}
    {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hb : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y)
      Γ j fun i => Sum.inr i)
    (hc : hb.cutRim.IsCutSphere k₀ C T.closure.orientation T.closure.base) {s : k₀}
    (h : ∀ x ∈ LinearMap.range (T.closure.projector k₀ Y ⟨r.1, r.2.1⟩), ∀ gr θ,
      hb.bandFunctional hc gr θ r.1 D.1⁻¹ (K.relative.map k₀ Y r D x) =
        s * hb.bandFunctional hc gr θ r.1 D.1⁻¹ x) :
    rangeValue k₀ r D K Y = s • LinearMap.id := by
  have hdim := categoryDim_ne_zero k₀ D.2 hD
  refine LinearMap.ext fun x => Subtype.ext ?_
  have hyK : (rangeValue k₀ r D K Y x).1 = K.relative.map k₀ Y r D x.1 :=
    (LinearMap.congr_fun (projector_comp_map k₀ K.relative Y r D hD) x.1).trans
      (congrArg _ ((mem_range_projector_iff k₀ _ _ hdim Y _).1 x.2))
  refine sub_eq_zero.1 (hb.eq_zero_of_mem_range_cylinderOperator hdim ⟨r.1, r.2.1⟩
    (inv_ne_zero hD) hc (by rwa [setOf_colours_eq_none]) (by rwa [setOf_colours_eq_none])
    (Submodule.sub_mem _ (rangeValue k₀ r D K Y x).2 (Submodule.smul_mem _ _ x.2))
    fun gr θ => ?_)
  show hb.bandFunctional hc gr θ r.1 D.1⁻¹ ((rangeValue k₀ r D K Y x).1 - s • x.1) = 0
  rw [map_sub, map_smul, hyK, h x.1 x.2 gr θ, smul_eq_mul, sub_self]

omit [Fintype κ] in
/-- **The map of the spines of the twist keeps the labels.** -/
theorem IsTwistOrdered.exists_labelledMap (hcut : IsCutThrough U annulusLoops γ N φ v)
    (hap : IsApart φ v (fun _ => 1) fun _ => 0) (hstr : IsStraight U.triangulation p)
    (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![a, b, c] ↔ 0 < area p a b c))
    (hord : IsTwistOrdered p hN φ v) {V : Type*}
    {ρ₀ ρ₁ : Fin U.triangulation.numVertices → V}
    (hlabφ : ∀ m, ρ₁ (φ m) = ρ₀ (φ m)) (hlabv : ∀ a ≤ N, ρ₁ (v 1 a) = ρ₀ (v 0 a)) :
    ∃ g : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart →
        U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      IsSpineMap U.closure.toMap (range Sum.inl) (spineEdges U φ v {0})
        U.closure.toMap (range Sum.inl) (spineEdges U φ v {1}) g ∧
      ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.edge ∈ spineEdges U φ v {0} →
          ρ₁ (g d).1.1 = ρ₀ d.1.1 ∧ ρ₁ (g d).1.2 = ρ₀ d.1.2 := by
  obtain ⟨g₀, hgφ, hgv, -, g, hgd, hg⟩ :=
    hord.exists_spineMap hN hcut hap hstr hP hcut hap hstr hP hord 0 1
  have hlabel : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ spineEdges U φ v {0} → ρ₁ (g d).1.1 = ρ₀ d.1.1 := fun d hd => by
    rw [show (g d).1.1 = g₀ d.1.1 from congrArg Prod.fst (hgd d hd)]
    rcases (hcut.onSpine_iff hap hN _).1 (⟨d, rfl, hd⟩ : OnSpine U.closure.toMap _ d.1.1) with
      ⟨m, hm⟩ | ⟨i, hi, b, -, hb, hm⟩
    · obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective m
      rw [← hm, hgφ, hlabφ]
    · obtain rfl := Finset.mem_singleton.1 hi
      rw [hm, hgv b hb.le, hlabv b hb.le]
  have hlabel' : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ spineEdges U φ v {0} →
        ρ₁ (g d).1.1 = ρ₀ d.1.1 ∧ ρ₁ (g d).1.2 = ρ₀ d.1.2 := fun d hd => by
    have hd' : (U.closure.toMap.flip d).edge ∈ spineEdges U φ v {0} := by
      rw [show (U.closure.toMap.flip d).edge = d.edge from U.closure.toMap.edge_flip_eq d]
      exact hd
    have e' := hlabel _ hd'
    rw [hg.flip_eq d hd] at e'
    exact ⟨hlabel d hd, e'⟩
  exact ⟨g, hg, hlabel'⟩

open Classical in
/-- **The value of the twist.**  If on the image of the operator of the cylinder the functional of
every band along the wound arc is `t` times that of the band of the same shape along the straight
one, every triangulated twist class between the surface and itself acts as `t⁻¹`. -/
theorem IsTwistOrdered.rangeValue_eq_smul_id (hD : D.1 ≠ 0) (h : IsProduct S f c)
    (e : κ ≃ Fin 2) (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i t = annulusModel c (γ i t))
    (hends : ∀ i, γ i 0 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
      γ i 1 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0))
    (hU : U.IsChordFree) (hcut : IsCutThrough U annulusLoops γ N φ v)
    (hstr : IsStraight U.triangulation p)
    (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![a, b, c] ↔ 0 < area p a b c))
    (hord : IsTwistOrdered p hN φ v)
    {ρ₀ ρ₁ : Fin U.triangulation.numVertices → ℕ} (hρ₀ : StrictMono ρ₀) (hρ₁ : StrictMono ρ₁)
    (hlabφ : ∀ m, ρ₁ (φ m) = ρ₀ (φ m)) (hlabv : ∀ a ≤ N, ρ₁ (v 1 a) = ρ₀ (v 0 a))
    (Y : κ → Center C) {t : k₀} (ht : t ≠ 0)
    (hscalar : ∀ {Rm : Type} [Finite Rm] {Sh : BandShape C Rm κ}
      {j : Rm → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
      {g : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart →
        U.triangulation.complex.toPreAbstractSimplicialComplex.Dart},
      IsSpineMap U.closure.toMap (range Sum.inl) (spineEdges U φ v {0})
        U.closure.toMap (range Sum.inl) (spineEdges U φ v {1}) g →
      (∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.edge ∈ spineEdges U φ v {0} →
          ρ₁ (g d).1.1 = ρ₀ d.1.1 ∧ ρ₁ (g d).1.2 = ρ₀ d.1.2) →
      ∀ (h₀ : IsBandIn Sh U.closure.toMap U.closure.orientation U.closure.base
          (U.closure.colours Y) (spineEdges U φ v {0}) j fun i => Sum.inr i)
        (hs₀ : h₀.cutRim.IsCutSphere k₀ C U.closure.orientation U.closure.base)
        (h₁ : IsBandIn Sh U.closure.toMap U.closure.orientation U.closure.base
          (U.closure.colours Y) (spineEdges U φ v {1}) (g ∘ j) fun i => Sum.inr i)
        (hs₁ : h₁.cutRim.IsCutSphere k₀ C U.closure.orientation U.closure.base) gr θ,
        ∀ x ∈ LinearMap.range (U.closure.projector k₀ Y ⟨r.1, r.2.1⟩),
          h₁.bandFunctional hs₁ gr θ r.1 D.1⁻¹ x = t * h₀.bandFunctional hs₀ gr θ r.1 D.1⁻¹ x)
    {a : Class S S} (ha : a.IsDehnTwist) {V : TwoBordism S S} (hV : Class.mk V = a)
    (K : CobordismTriangulation (bendTwo V) U U) :
    rangeValue k₀ r D K Y = t⁻¹ • LinearMap.id := by
  have hN0 : 0 < N := by omega
  have : PreconnectedSpace S.bendIn.carrier := (connectedSpace_product c).toPreconnectedSpace
  have : Nonempty κ := ⟨e.symm 0⟩
  have hdim := categoryDim_ne_zero k₀ D.2 hD
  have hap := isApart_twist hγ hends hN0 hcut
  obtain ⟨q₀, L, G, rfl, hL, hLc, hLfix, hG, hbij, h0, hGfix, h1⟩ := exists_annulusTwist h ha
  obtain ⟨g, hg, hlabel'⟩ := hord.exists_labelledMap hcut hap hstr hP hlabφ hlabv
  have hτ : BijOn (fun _ : Fin 2 => (1 : Fin 2)) ↑({0} : Finset (Fin 2))
      ↑({1} : Finset (Fin 2)) :=
    ⟨fun _ _ => Finset.mem_singleton_self _, fun x hx y hy _ =>
      (Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm,
      fun x hx => ⟨0, Finset.mem_singleton_self _, (Finset.mem_singleton.1 hx).symm⟩⟩
  have hspine := (hcut.movedSurface (S' := S.bendIn) L hL hLfix).samePoints hcut hτ
    (fun i hi s hs => injective_annulusModel (c := c) (by
      obtain rfl := Finset.mem_singleton.1 hi
      rw [← hγ 1 s hs, twistArc_one, hγ 0 s hs]
      exact (hLc _).symm)) hρ₀.injective hρ₁.injective hlabφ
    fun i hi b hb => by
      obtain rfl := Finset.mem_singleton.1 hi
      exact hlabv b hb
  obtain ⟨hf₀, hs₀⟩ := isSphereSpine_twist e hγ hends hN hcut 0
  obtain ⟨hf₁, hs₁⟩ := isSphereSpine_twist e hγ hends hN hcut 1
  obtain ⟨Rm, _, Sh, j, hb₀, hc₀⟩ := exists_isBandIn_of_spine U.closure k₀ hdim hs₀ Y
  obtain ⟨hb₁, hc₁, hmove⟩ := exists_bandFunctional_comp_of_isotopic_spine Y r D hD hU
    (f := annulusModel c) contMDiff_annulusModel injective_annulusModel
    bijective_mfderiv_annulusModel (Pieces.bendInDiffeo q₀) G hG hbij h0 hGfix
    hρ₀ hρ₁ hf₀ hs₀ hf₁ hs₁ hg (fun d hd => (hlabel' d hd).1)
    (fun a b a' b' ha hb he z hz hz' => (h1 _).trans (hspine a b a' b' ha hb he z hz hz')) hb₀ hc₀
  refine rangeValue_eq_smul_id_of_band r D hD K hf₀ hs₀ hb₀ hc₀ fun x hx gr θ => ?_
  have hmem : K.relative.map k₀ Y r D x ∈
      LinearMap.range (U.closure.projector k₀ Y ⟨r.1, r.2.1⟩) :=
    (mem_range_projector_iff k₀ _ _ hdim Y _).2
      ((LinearMap.congr_fun (projector_comp_map k₀ K.relative Y r D hD) x).trans
        (congrArg _ ((mem_range_projector_iff k₀ _ _ hdim Y _).1 hx)))
  have e₁ := hmove _ (Pieces.mk_bendTwo_eq_ofDiffeo hV) K gr θ x hx
  rw [hscalar hg hlabel' hb₀ hc₀ hb₁ hc₁ gr θ _ hmem] at e₁
  rw [← e₁, inv_mul_cancel_left₀ ht]

end ShortProofs.TuraevViroExtended
