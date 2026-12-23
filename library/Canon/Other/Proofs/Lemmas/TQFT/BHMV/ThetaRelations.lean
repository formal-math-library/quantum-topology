import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.RelationPreimage
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# The skein relations in the values of `θ_p`

If the invariant of each connected closed manifold containing a link is a linear function of the
skein class of the link, then the values of `θ_p` satisfy the two skein relations: the ball of a
relation lies in one component, and the links in the other components do not change.

## Main results

* `Canon.WeightedBordism.thetaValue_kauffmanTriple`
* `Canon.WeightedBordism.thetaValue_trivialCircleExtension`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- A linear relation in one factor holds for the products. -/
theorem prod_eq_mul_prod_add_mul_prod {ι R : Type*} [Fintype ι] [CommRing R] {x y z : ι → R}
    {c d : R} (i₀ : ι) (h₀ : x i₀ = c * y i₀ + d * z i₀)
    (h : ∀ i, i ≠ i₀ → y i = x i ∧ z i = x i) :
    ∏ i, x i = c * ∏ i, y i + d * ∏ i, z i := by
  classical
  have e : ∀ u : ι → R, (∀ i, i ≠ i₀ → u i = x i) →
      ∏ i, u i = u i₀ * ∏ i ∈ Finset.univ.erase i₀, x i := fun u hu => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    exact congrArg _ (Finset.prod_congr rfl fun i hi => hu i (Finset.ne_of_mem_erase hi))
  rw [e x fun _ _ => rfl, e y fun i hi => (h i hi).1, e z fun i hi => (h i hi).2, h₀]
  ring

variable {n : ℕ} {M : Fin n → ClosedOrientedManifold 3}
  {W : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty}
  {f : ∀ i, (M i).carrier → W.bordism.carrier}

/-- A positive embedding of space into a closed bordism meets only one of the connected parts of a
decomposition, and lifts to it. -/
theorem exists_lift_part (hf : ∀ i, ConnectedSpace (M i).carrier ∧ Injective (f i) ∧
      IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (f i) ∧
      IsOrientationPreserving (M i).orientation W.bordism.orientation (f i))
    (hfd : Pairwise (onFun Disjoint fun i => range (f i))) (hfu : (⋃ i, range (f i)) = univ)
    {φ : EuclideanSpace ℝ (Fin 3) → W.bordism.carrier}
    (hφ : Skein.IsPositiveEmbedding W.bordism.orientation φ) :
    ∃ i₀ ψ, Skein.IsPositiveEmbedding (M i₀).orientation ψ ∧ f i₀ ∘ ψ = φ ∧
      ∀ i, i ≠ i₀ → Disjoint (range (f i)) (range φ) := by
  obtain ⟨i₀, z, hz⟩ := mem_iUnion.1 (hfu.ge (mem_univ (φ 0)))
  obtain ⟨hc, hif, hdf, hof⟩ := hf i₀
  have hr : range φ ⊆ range (f i₀) := (isPreconnected_range hφ.1.continuous).subset_isClopen
    ⟨(isCompact_range hdf.contMDiff.continuous).isClosed, hdf.isOpen_range⟩ ⟨_, ⟨0, rfl⟩, z, hz⟩
  obtain ⟨ψ, hψ, he⟩ := hφ.exists_lift hdf hif hof hr
  exact ⟨i₀, ψ, hψ, he, fun i hi => (hfd hi).mono_right hr⟩

/-- A framed link in a part whose framed points are known is determined in the skein module. -/
theorem SkeinModule.mk_eq_mk_of_support_eq {A : ClosedOrientedManifold 3} {a : ℂˣ}
    {L L' : FramedLink (𝓡 3) A.carrier} (h : L.support = L'.support) :
    SkeinModule.mk A.orientation ℂ a L = SkeinModule.mk A.orientation ℂ a L' :=
  mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq h)

namespace WeightedBordism

variable {p : ℕ} {a : ℂˣ}

/-- If the invariants of connected manifolds are linear in the skein class, the values of `θ_p`
satisfy the Kauffman bracket relation. -/
theorem thetaValue_kauffmanTriple
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K))
    {W : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty}
    {L LA LB : FramedLink (collarModel 2) W.bordism.carrier}
    (h : Skein.IsKauffmanTriple W.bordism.orientation L LA LB) {hL hA hB} {x xA xB : ℂ}
    (hx : (W.withLink L hL).IsThetaValue p a x) (hxA : (W.withLink LA hA).IsThetaValue p a xA)
    (hxB : (W.withLink LB hB).IsThetaValue p a xB) :
    x = (a : ℂ) * xA + (↑a⁻¹ : ℂ) * xB := by
  have hx' := hx
  obtain ⟨n, M, f, -, -, hf, hfd, hfu, -⟩ := hx'
  obtain ⟨K, v, hK, hv, rfl⟩ := hx.exists_links hf hfd hfu
  obtain ⟨KA, vA, hKA, hvA, rfl⟩ := hxA.exists_links (W := W.withLink LA hA) hf hfd hfu
  obtain ⟨KB, vB, hKB, hvB, rfl⟩ := hxB.exists_links (W := W.withLink LB hB) hf hfd hfu
  obtain ⟨φ, C, hφ, h₁, h₂, h₃⟩ := h
  obtain ⟨i₀, ψ, hψ, rfl, hd⟩ := exists_lift_part (W := W) hf hfd hfu hφ
  choose Φ hΦ using fun i => hlin (M i) (hf i).1
  have hi : ∀ i, v i = Φ i (SkeinModule.mk _ ℂ a (K i)) ∧
      vA i = Φ i (SkeinModule.mk _ ℂ a (KA i)) ∧ vB i = Φ i (SkeinModule.mk _ ℂ a (KB i)) :=
    fun i => ⟨hΦ i _ _ (hv i), hΦ i _ _ (hvA i), hΦ i _ _ (hvB i)⟩
  show LinkDiagram.bhmvKappa p a ^ W.weight * ∏ i, v i =
    (a : ℂ) * (LinkDiagram.bhmvKappa p a ^ W.weight * ∏ i, vA i) +
      (↑a⁻¹ : ℂ) * (LinkDiagram.bhmvKappa p a ^ W.weight * ∏ i, vB i)
  rw [prod_eq_mul_prod_add_mul_prod (x := v) (y := vA) (z := vB) (c := (a : ℂ))
    (d := (↑a⁻¹ : ℂ)) i₀ ?_ fun i hi' => ?_]
  · ring
  · obtain ⟨-, hif, hdf, hof⟩ := hf i₀
    have himm : ∀ z, Injective (mfderiv (𝓡 3) (collarModel 2) (f i₀) z) := hof.injective_mfderiv
    have ht : Skein.IsKauffmanTriple (M i₀).orientation (K i₀) (KA i₀) (KB i₀) :=
      ⟨ψ, _, hψ, h₁.preimage hψ.2.1 hdf.contMDiff hif himm (hK i₀),
        h₂.preimage hψ.2.1 hdf.contMDiff hif himm (hKA i₀),
        h₃.preimage hψ.2.1 hdf.contMDiff hif himm (hKB i₀)⟩
    rw [(hi i₀).1, (hi i₀).2.1, (hi i₀).2.2, SkeinModule.mk_kauffmanTriple ht, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul]
  · have e₁ := h₁.preimage_of_disjoint (hd i hi') (hK i)
    have e₂ := h₂.preimage_of_disjoint (hd i hi') (hKA i)
    have e₃ := h₃.preimage_of_disjoint (hd i hi') (hKB i)
    rw [(hi i).1, (hi i).2.1, (hi i).2.2,
      SkeinModule.mk_eq_mk_of_support_eq (e₂.trans e₁.symm),
      SkeinModule.mk_eq_mk_of_support_eq (e₃.trans e₁.symm)]
    exact ⟨rfl, rfl⟩

/-- If the invariants of connected manifolds are linear in the skein class, a trivial circle
multiplies the values of `θ_p` by `-(A² + A⁻²)`. -/
theorem thetaValue_trivialCircleExtension
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K))
    {W : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty}
    {L L' : FramedLink (collarModel 2) W.bordism.carrier}
    (h : Skein.IsTrivialCircleExtension W.bordism.orientation L L') {hL hL'} {x x' : ℂ}
    (hx : (W.withLink L hL).IsThetaValue p a x) (hx' : (W.withLink L' hL').IsThetaValue p a x') :
    x' = -((a : ℂ) ^ 2 + (↑a⁻¹ : ℂ) ^ 2) * x := by
  have hx₀ := hx
  obtain ⟨n, M, f, -, -, hf, hfd, hfu, -⟩ := hx₀
  obtain ⟨K, v, hK, hv, rfl⟩ := hx.exists_links hf hfd hfu
  obtain ⟨K', v', hK', hv', rfl⟩ := hx'.exists_links (W := W.withLink L' hL') hf hfd hfu
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨i₀, ψ, hψ, rfl, hd⟩ := exists_lift_part (W := W) hf hfd hfu hφ
  choose Φ hΦ using fun i => hlin (M i) (hf i).1
  have hi : ∀ i, v i = Φ i (SkeinModule.mk _ ℂ a (K i)) ∧
      v' i = Φ i (SkeinModule.mk _ ℂ a (K' i)) := fun i => ⟨hΦ i _ _ (hv i), hΦ i _ _ (hv' i)⟩
  show LinkDiagram.bhmvKappa p a ^ W.weight * ∏ i, v' i =
    -((a : ℂ) ^ 2 + (↑a⁻¹ : ℂ) ^ 2) * (LinkDiagram.bhmvKappa p a ^ W.weight * ∏ i, v i)
  rw [prod_eq_mul_prod_add_mul_prod (x := v') (y := v) (z := v)
    (c := -((a : ℂ) ^ 2 + (↑a⁻¹ : ℂ) ^ 2)) (d := 0) i₀ ?_ fun i hi' => ?_]
  · ring
  · obtain ⟨-, hif, hdf, hof⟩ := hf i₀
    have ht : Skein.IsTrivialCircleExtension (M i₀).orientation (K i₀) (K' i₀) := by
      refine ⟨ψ, hψ, ?_⟩
      have := h.preimage hψ.2.1 hdf.contMDiff hif hof.injective_mfderiv (hK' i₀)
      exact (hK i₀).symm ▸ this
    rw [(hi i₀).1, (hi i₀).2, SkeinModule.mk_trivialCircleExtension ht, map_smul, smul_eq_mul,
      zero_mul, add_zero]
  · have e : (K i).support = (K' i).support :=
      (hK i).trans (h.preimage_of_disjoint (hd i hi') (hK' i)).symm
    rw [(hi i).1, (hi i).2, SkeinModule.mk_eq_mk_of_support_eq e]
    exact ⟨rfl, rfl⟩

end WeightedBordism

end Canon

end
