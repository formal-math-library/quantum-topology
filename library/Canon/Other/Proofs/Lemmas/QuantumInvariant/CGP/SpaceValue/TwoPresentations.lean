import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AuxiliaryLoop
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ComparisonFormula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Deletion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DualSurgery
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.KirbyLift

/-!
# Two presentations of a coloured triple

Summed over the colours of the first link, the formula of the dual surgery weights its new cores
by the deletion weights beside the second link. The cores are deleted, and what is left compares
the normalised values of the two presentations.

## Main results

* `Canon.ColouredTriple.normalizedValue_valueWithLoops_eq`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule UnrolledQuantumGroup Link
open Link.IsOpenTubeFamily (sphereTube)

variable {r : ℕ} [r.AtLeastTwo]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A graph with a loop of projective colour has a projective strand. -/
lemma SpaceRibbonGraph.hasProjectiveStrand_withLoops_of_colour (G : SpaceRibbonGraph r)
    (L : FramedLink (𝓡 3) E3) (c : Fin L.numComponents → UnrolledWeightModule r)
    (hd : Disjoint L.image G.1.image) (i : Fin L.numComponents) (hi : Projective (c i)) :
    (G.withLoops L c hd).HasProjectiveStrand := by
  refine ⟨.inl (Fin.castAdd G.1.numLoops i), ?_⟩
  show Projective (Fin.append c G.1.loopColour (Fin.castAdd G.1.numLoops i))
  rwa [Fin.append_left]

/-- The expansion of the value with the loops of a link in space. -/
private lemma valueWithLoops_expand (G : SpaceRibbonGraph r) (L : SpatialFramedLink)
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ)
    (hd : Disjoint L.toFramedLink.image G.1.image) :
    G.valueWithLoops L.toFramedLink Ω =
      ∑ c ∈ Fintype.piFinset fun i : Fin L.numComponents => (Ω i).support,
        (∏ i : Fin L.numComponents, Ω i (c i)) * (G.withLoops L.toFramedLink c hd).value := by
  classical
  exact dif_pos hd

namespace ColouredTriple

variable {X : ColouredTriple r} {L L' : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
  {τ' : Fin L'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → X.manifold.carrier}
  {σ' : Fin L'.numComponents → ℝ × ℂ → X.manifold.carrier} {G G' : SpaceRibbonGraph r}
  {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {g' : Fin L'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- The two presentations with Kirby colours have one normalised value, where the formula of the
dual surgery holds in each colouring of the first link and cores of degree zero may be deleted. -/
theorem normalizedValue_valueWithLoops_eq (hr : ¬ 4 ∣ r)
    (hX : X.IsCompatible)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G g)
    (hτ' : L'.toLink.HasTubeFramings τ' L'.framingNumber)
    (hg' : L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ') (hR' : X.IsReadBy L' ψ' G' g')
    (hne' : L'.numComponents ≠ 0)
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ)
    (hΩ : ∀ i, IsKirbyColour r (g i) (Ω i))
    (Ω' : Fin L'.numComponents → UnrolledWeightModule r →₀ ℂ)
    (hΩ' : ∀ i, IsKirbyColour r (g' i) (Ω' i))
    (hstep : ∀ (ψ₁ : SphereThree → X.manifold.carrier)
      (τ₁ : Fin L.numComponents → ℝ × ℂ → E3)
      (σ₁ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (P : SphereSurgery)
      (e : Fin L'.numComponents ⊕ Fin L.numComponents ≃ Fin P.link.numComponents),
      L.toLink.HasTubeFramings τ₁ L.framingNumber →
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube τ₁) →
      L.toLink.IsSurgeryGluing X.manifold.orientation τ₁ ψ₁ σ₁ → X.IsReadBy L ψ₁ G g →
      (∀ i t, P.link.curve (e (.inl i)) t = L'.curve i t) →
      (∀ i, P.link.framingNumber (e (.inl i)) = L'.framingNumber i) →
      (∃ δ > 0, ∀ j p, P.core (e (.inr j)) p = toSphereThree (τ₁ j (p.1, squeeze δ p.2))) →
      (∀ i t, P.core (e (.inl i)) (t, 0) ∉ L.toLink.sphereImage ∧
        P.core (e (.inl i)) (t, 0) ≠ SphereThree.northPole) →
      (∀ q ∉ P.link.toLink.sphereImage, q ∉ L'.toLink.sphereImage ∧
        P.glue q ∉ L.toLink.sphereImage ∧ ψ₁ (P.glue q) = ψ' q) →
      Disjoint P.link.toLink.image G'.1.image →
      EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) G'.1 G.inSphere →
      ∀ b : Fin L.numComponents → ℂ, (∀ j, QuotientAddGroup.mk (b j + r - 1) = g j) →
      ∀ (K : SpatialFramedLink) (eK : Fin K.numComponents ≃ Fin L.numComponents),
      (∀ i t, K.curve i t = P.link.curve (e (.inr (eK i))) t ∧
        K.framing i t = P.link.framing (e (.inr (eK i))) t) →
      ∀ (hd : Disjoint L.toFramedLink.image G.1.image)
        (hdK : Disjoint K.toFramedLink.image G'.1.image),
      ∑ k : Fin K.numComponents → Fin r,
          (∏ i, (-1 : ℂ) ^ (r - 1) * r *
            qPow r (-(((r : ℂ) - 1 - 2 * (k i : ℕ)) * b (eK i)))) *
            (G'.withLoops K.toFramedLink
              (fun i => highestWeightModule r ((r : ℂ) - 1 - 2 * (k i : ℕ))) hdK).valueWithLoops
                L'.toFramedLink Ω' =
        P.normalisation r *
          (G.withLoops L.toFramedLink (fun j => highestWeightModule r (b j)) hd).value) :
    L.normalizedValue r (G.valueWithLoops L.toFramedLink Ω) =
      L'.normalizedValue r (G'.valueWithLoops L'.toFramedLink Ω') := by
  classical
  obtain ⟨ψ₁, τ₁, σ₁, P, e, hτ₁, hpos, hg₁, hR₁, hcurve, hfr, hcoreK, hcore', hext, hdP, hcP,
    hω, hnorm⟩ := exists_dualSurgery hr hτ hg hR hτ' hg' hR'
  refine (hnorm _ _ ?_).symm
  let inK : Fin L.numComponents → Fin P.link.numComponents := fun j => e (.inr j)
  let K : SpatialFramedLink :=
    { numComponents := L.numComponents
      curve := fun j => P.link.curve (inK j)
      smooth := fun _ => P.link.smooth _
      periodic := fun _ => P.link.periodic _
      deriv_ne_zero := fun _ => P.link.deriv_ne_zero _
      eq_imp := fun _ _ s t h => (P.link.eq_imp _ _ s t h).imp
        (fun h' => Sum.inr_injective (e.injective h')) id
      framing := fun j => P.link.framing (inK j)
      isFraming := fun _ => P.link.isFraming _ }
  have hd : Disjoint L.toFramedLink.image G.1.image := by
    rw [L.toFramedLink_image_eq]; exact hR₁.disjoint
  have hd' : Disjoint L'.toFramedLink.image G'.1.image := by
    rw [L'.toFramedLink_image_eq]; exact hR'.disjoint
  have hKP : K.toLink.image ⊆ P.link.toLink.image := fun x hx => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨inK j, t, rfl⟩
  have hdK : Disjoint K.toFramedLink.image G'.1.image := by
    rw [K.toFramedLink_image_eq]; exact hdP.mono_left hKP
  have hKL : Disjoint L'.toFramedLink.image K.toFramedLink.image := by
    rw [L'.toFramedLink_image_eq, K.toFramedLink_image_eq]
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hx'
    exact Sum.inr_ne_inl (e.injective
      (P.link.eq_imp (inK j) (e (.inl i)) t s (ht.trans (hcurve i s).symm)).1)
  choose α hα hgα hΩα using hΩ
  let c : Fin r → ℂ := fun m => (r : ℂ) - 1 - 2 * (m : ℕ)
  let b : (Fin L.numComponents → Fin r) → Fin L.numComponents → ℂ :=
    fun k i => α i + r - 1 - 2 * (k i : ℕ)
  have hb : ∀ k i, QuotientAddGroup.mk (b k i + r - 1) = g i := fun k i => by
    rw [← hgα i]
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
      ⟨(k i : ℤ) - r + 1, ?_⟩)
    simp only [b, zsmul_eq_mul]; push_cast; ring
  let w : Fin L.numComponents → Fin r → Fin r → ℂ := fun i m k =>
    modifiedDim r (α i + r - 1 - 2 * (k : ℕ)) *
      ((-1) ^ (r - 1) * r * qPow r (-(c m) * (α i + r - 1 - 2 * (k : ℕ))))
  have hw : ∀ i m, ∑ k, w i m k = deletionWeight r (α i) (-(c m)) := fun i m =>
    Fin.sum_univ_eq_sum_range (fun k => modifiedDim r (α i + r - 1 - 2 * k) *
      ((-1) ^ (r - 1) * r * qPow r (-(c m) * (α i + r - 1 - 2 * k)))) r
  let W : (Fin L.numComponents → Fin r) → ℂ := fun m =>
    (G'.withLoops K.toFramedLink (fun i => highestWeightModule r (c (m i))) hdK).valueWithLoops
      L'.toFramedLink Ω'
  -- the colours of the first link, summed with their modified dimensions
  have hL : P.normalisation r * G.valueWithLoops L.toFramedLink Ω =
      ∑ m : Fin L.numComponents → Fin r, (∏ i, deletionWeight r (α i) (-(c (m i)))) * W m := by
    rw [valueWithLoops_expand G L Ω hd,
      sum_piFinset_support_mul_eq Ω _ _ (fun i => (hΩα i).trans (kirbyColour_eq_sum_fin (α i)))
        fun c => (G.withLoops L.toFramedLink c hd).value, Finset.mul_sum]
    simp only [← hw, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (mul_left_comm _ _ _).trans ?_
    refine (congrArg (_ * ·) (hstep ψ₁ τ₁ σ₁ P e hτ₁ hpos hg₁ hR₁ hcurve hfr hcoreK hcore' hext hdP
      hcP (b k) (hb k) K (Equiv.refl _) (fun _ _ => ⟨rfl, rfl⟩) hd hdK).symm).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    show _ * ((∏ i, _) * W m) = (∏ i, w i (m i) (k i)) * W m
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg (· * W m) (Finset.prod_congr rfl fun i _ => ?_)
    simp only [w, b, c, Equiv.refl_apply, neg_mul]
  -- the new cores are deleted in each colouring of the second link
  rw [hL]
  have hLK : ∀ m : Fin L.numComponents → Fin r, Disjoint L'.toFramedLink.image
      (G'.withLoops K.toFramedLink (fun i => highestWeightModule r (c (m i))) hdK).1.image :=
    fun m => by
      rw [SpaceRibbonGraph.image_withLoops]; exact hKL.union_right hd'
  simp only [W, valueWithLoops_expand _ L' Ω' hd', fun m => valueWithLoops_expand _ L' Ω' (hLK m),
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' hc' => ?_
  have hc'' := fun i => Fintype.mem_piFinset.1 hc' i
  have hKR : Disjoint K.toFramedLink.image (G'.withLoops L'.toFramedLink c' hd').1.image := by
    exact (SpaceRibbonGraph.image_withLoops (L := L'.toFramedLink) c' hd').symm ▸
      hKL.symm.union_right hdK
  obtain ⟨θ, hθ, hθω⟩ := SpaceRibbonGraph.exists_class_withLoops hX hg' hR' c'
    (fun i => weightDegree_of_mem_support_of_isKirbyColour (hΩ' i) (hc'' i)) hd'
  have hdel := SpaceRibbonGraph.valueWithLoops_deletion hr
    (G'.withLoops L'.toFramedLink c' hd')
    (SpaceRibbonGraph.hasProjectiveStrand_withLoops_of_colour G' _ c' hd'
      ⟨0, Nat.pos_of_ne_zero hne'⟩ (projective_of_isKirbyColour (hΩ' _) (hc'' _)))
    K hKR θ hθ α hα fun j γ hγ => by
      obtain ⟨γ', hγ'⟩ := SpaceRibbonGraph.exists_glue_loop hg' hR' c' hd' γ
      rw [hθω γ γ' hγ', hω j γ' fun t => (hγ' _).trans (congrArg ψ' (hγ t))]
      exact (hgα j).symm
  rw [mul_left_comm, ← hdel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [SpaceRibbonGraph.value_withLoops_withLoops_comm hKL c' _ hd' hdK (hLK m) hKR]
  ring

end ColouredTriple

end Canon

end
