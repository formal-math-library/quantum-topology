import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgerySpatialPart
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AuxiliaryLoop
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AuxiliaryPair
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AvoidCurves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Class
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Comparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Continuity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Motion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Parallel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Pullback
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.PulledLink
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses

/-!
# The surgery formula passes along a comparison

Let two surgeries of the sphere compare. To a graph off the new cores of both an auxiliary knot is
added whose colour makes every degree of the second surgery generic. The formula of the second
then holds for the first near the colours `r - 1` and `r + 1`, and in the limit the difference of
these colours multiplies both sides by one factor, which is not zero.

## Main results

* `Canon.SphereSurgery.exists_pulledLink`
* `Canon.SphereSurgery.valueWithLoops_sub`
* `Canon.SphereSurgery.HasFormula.of_compares`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- A loop coloured `V_(r-1)` minus `V_(r+1)` multiplies values by one minus the phase of the
class on it. -/
def SpaceRibbonGraph.HasLoopPhases (r : ℕ) [r.AtLeastTwo] : Prop :=
  ∀ (R : SpaceRibbonGraph r), R.HasProjectiveStrand →
    ∀ (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
    (R.sphereTriple θ).IsCompatible →
    ∀ (U : SpatialFramedLink), U.numComponents = 1 →
    ∀ (hd : Disjoint U.toFramedLink.image R.1.image) (i₀ : Fin U.numComponents)
      (γ : C(Circle, ↥R.inSphere.imageᶜ)),
    (∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) : SphereThree) = toSphereThree (U.curve i₀ t)) →
    ∀ z : ℂ, θ (loopHomologyClass γ) = QuotientAddGroup.mk z →
      (R.withLoops U.toFramedLink (fun _ => highestWeightModule r ((r : ℂ) - 1)) hd).value -
        (R.withLoops U.toFramedLink (fun _ => highestWeightModule r ((r : ℂ) + 1)) hd).value =
        (1 - Complex.exp (2 * Real.pi * Complex.I * z)) * R.value

/-- A link off the new cores and off what the point at infinity becomes is seen beside the surgery
link, with the graph it is added to. -/
lemma SphereSurgery.exists_pulledLink (P : SphereSurgery) (U : SpatialFramedLink)
    (hcore : ∀ i t j s, P.core i (t, 0) ≠ toSphereThree (U.curve j s))
    (hpole : ∀ j s, toSphereThree (U.curve j s) ≠ P.glue SphereThree.northPole)
    (G G' : SpaceRibbonGraph r)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) G.1 G'.inSphere)
    (hd : Disjoint U.toFramedLink.image G'.1.image) :
    ∃ (U₂ : SpatialFramedLink) (e : Fin U₂.numComponents ≃ Fin U.numComponents)
      (hd₂ : Disjoint U₂.toFramedLink.image G.1.image),
      Disjoint P.link.toLink.image U₂.toLink.image ∧
      (∀ j t, P.glue (toSphereThree (U₂.curve j t)) = toSphereThree (U.curve (e j) t)) ∧
      ∀ V : UnrolledWeightModule r,
        EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree)
          (G.withLoops U₂.toFramedLink (fun _ => V) hd₂).1
          (G'.withLoops U.toFramedLink (fun _ => V) hd).inSphere := by
  have hF : toSphereThree '' U.toLink.image ⊆ P.glue '' P.link.toLink.sphereImageᶜ := by
    rintro _ ⟨_, hx, rfl⟩
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    rcases P.gluing.cover (toSphereThree (U.curve j s)) with h | ⟨i, t, h⟩
    · exact h
    · exact absurd h (hcore i t j s)
  have hp : P.glue SphereThree.northPole ∉ toSphereThree '' U.toLink.image := by
    rintro ⟨_, hx, e⟩
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    exact hpole j s e
  obtain ⟨U₂, e, hL, hcurve, hcar⟩ := P.exists_pullback_link (r := r) U hF hp
  have h := fun V : UnrolledWeightModule r =>
    SpaceRibbonGraph.isCarriedBy_withLoops_inSphere (L := U₂.toFramedLink) (L' := U.toFramedLink)
      (c := fun _ => V) (c' := fun _ => V) hc (hcar fun _ => V) hd
  exact ⟨U₂, e, (h (highestWeightModule r 0)).fst, hL, hcurve, fun V => (h V).snd⟩

/-- Kirby colours are made of modules of their degree. -/
lemma weightDegree_of_mem_support_of_isKirbyColour {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {Ω : UnrolledWeightModule r →₀ ℂ} (hΩ : IsKirbyColour r g Ω) {V : UnrolledWeightModule r}
    (hV : V ∈ Ω.support) : weightDegree g V := by
  classical
  obtain ⟨α, -, rfl, rfl⟩ := hΩ
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hV)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hk)
  refine weightDegree_highestWeightModule_iff.2
    (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨(r : ℤ) - 1 - k, ?_⟩))
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- Beside the Kirby coloured link, a loop coloured `V_(r-1)` minus `V_(r+1)` multiplies the value
by one minus the phase of the class on what it becomes. -/
lemma SphereSurgery.valueWithLoops_sub (hsub : SpaceRibbonGraph.HasLoopPhases r) (P : SphereSurgery)
    (G G' : SpaceRibbonGraph r)
    (θ : singularHomology 1 ↥G'.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (g : Fin P.link.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (G'.sphereTriple θ).IsCompatible) (hR : (G'.sphereTriple θ).IsReadBy P.link P.glue G g)
    (hP : G.HasProjectiveStrand) (Ω : Fin P.link.numComponents → UnrolledWeightModule r →₀ ℂ)
    (hΩ : ∀ i, IsKirbyColour r (g i) (Ω i))
    (U₂ : SpatialFramedLink) (hU : U₂.numComponents = 1)
    (hd : Disjoint U₂.toFramedLink.image G.1.image) (hL : Disjoint P.link.toLink.image
      U₂.toLink.image)
    (i₀ : Fin U₂.numComponents) (γ : C(Circle, ↥G'.inSphere.imageᶜ)) (z : ℂ)
    (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) : SphereThree) =
      P.glue (toSphereThree (U₂.curve i₀ t)))
    (hz : θ (loopHomologyClass γ) = QuotientAddGroup.mk z) :
    (G.withLoops U₂.toFramedLink (fun _ => highestWeightModule r ((r : ℂ) - 1)) hd).valueWithLoops
        P.link.toFramedLink Ω -
      (G.withLoops U₂.toFramedLink (fun _ => highestWeightModule r ((r : ℂ) + 1)) hd).valueWithLoops
        P.link.toFramedLink Ω =
      (1 - Complex.exp (2 * Real.pi * Complex.I * z)) *
        G.valueWithLoops P.link.toFramedLink Ω := by
  have hLU : Disjoint P.link.toFramedLink.image U₂.toFramedLink.image := by
    rwa [P.link.toFramedLink_image_eq, U₂.toFramedLink_image_eq]
  have hLG : Disjoint P.link.toFramedLink.image G.1.image := by
    rw [P.link.toFramedLink_image_eq]
    exact hR.disjoint
  refine SpaceRibbonGraph.valueWithLoops_sub_eq hLU hLG hd Ω _ _ _ fun c hc hUc => ?_
  obtain ⟨θc, hθc, hval⟩ := SpaceRibbonGraph.exists_class_withLoops (X :=
    G'.sphereTriple θ) hθ P.gluing hR c
    (fun i => weightDegree_of_mem_support_of_isKirbyColour (hΩ i) (hc i)) hLG
  have him : (G.withLoops P.link.toFramedLink c hLG).inSphere.image =
      toSphereThree '' (G.withLoops P.link.toFramedLink c hLG).1.image :=
    (G.withLoops P.link.toFramedLink c hLG).1.image_map _ _ _
  have hoff : ∀ t, toSphereThree (U₂.curve i₀ t) ∈
      (G.withLoops P.link.toFramedLink c hLG).inSphere.imageᶜ := fun t hm => by
    obtain ⟨x, hx, e⟩ := him ▸ hm
    exact disjoint_left.1 hUc (U₂.toFramedLink_image_eq.symm ▸ mem_iUnion.2 ⟨i₀, t, rfl⟩)
      (toSphereThree_injective e ▸ hx)
  obtain ⟨γc, hγc⟩ := exists_circleMap_of_periodic
    (f := fun t => (⟨_, hoff t⟩ : ↥(G.withLoops P.link.toFramedLink c hLG).inSphere.imageᶜ))
    ((continuous_toSphereThree.comp (U₂.smooth i₀).continuous).subtype_mk _)
    (fun t => Subtype.ext (congrArg toSphereThree (U₂.periodic i₀ t)))
  have hγc' : ∀ w, (γ w : SphereThree) = P.glue (γc w) := fun w => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    have h1 := hγ (t / (2 * Real.pi))
    have h2 := congrArg Subtype.val (hγc (t / (2 * Real.pi)))
    rw [mul_div_cancel₀ t Real.two_pi_pos.ne'] at h1 h2
    rw [h1, h2]
  exact hsub _
    (SpaceRibbonGraph.hasProjectiveStrand_withLoops hP _ _ _) θc hθc U₂ hU hUc i₀ γc
    (fun t => congrArg Subtype.val (hγc t)) z ((hval γc γ hγc').trans hz)

/-- A value that is the integer multiple of a nonzero class moves off the integers nearby. -/
lemma eventually_ne_intCast_affine {a : ℂ} {k : ℤ} (h : k ≠ 0 ∨ ∀ m : ℤ, a ≠ m) (u₀ : ℂ) :
    ∀ᶠ u in 𝓝[≠] u₀, ∀ m : ℤ, a + k * (u - u₀) ≠ m := by
  have hc : Continuous fun u : ℂ => a + k * (u - u₀) := by fun_prop
  have hcl : IsClosed (range ((↑) : ℤ → ℂ) \ {a}) := by
    rw [show range ((↑) : ℤ → ℂ) \ {a} = (↑) '' {m : ℤ | (m : ℂ) ≠ a} by ext; aesop]
    exact Complex.isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete _)
  have hmem : a + k * (u₀ - u₀) ∈ (range ((↑) : ℤ → ℂ) \ {a})ᶜ := by simp
  have h1 : ∀ᶠ u in 𝓝 u₀, a + k * (u - u₀) ∈ (range ((↑) : ℤ → ℂ) \ {a})ᶜ :=
    hc.continuousAt.eventually_mem (hcl.isOpen_compl.mem_nhds hmem)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with u hu hne m hm
  by_cases ha : (m : ℂ) = a
  · rcases h with hk | hn
    · rw [ha] at hm
      rcases mul_eq_zero.1 (add_eq_left.1 hm) with h0 | h0
      · exact hk (by exact_mod_cast h0)
      · exact hne (sub_eq_zero.1 h0)
    · exact hn m ha.symm
  · exact hu ⟨⟨m, hm.symm⟩, fun e => ha (hm.symm.trans e)⟩

/-- Comparing with a surgery that has the surgery formula gives it. -/
theorem SphereSurgery.HasFormula.of_compares (hsub : SpaceRibbonGraph.HasLoopPhases r)
    {A B : SphereSurgery} {c : ℂ}
    (hAB : A.Compares B r c) (hne : A.link.numComponents ≠ 0)
    (hc : c * B.normalisation r = A.normalisation r) (hB : B.HasFormula r) : A.HasFormula r := by
  intro G₀ G₀' θ₀ gA ΩA hθ₀ hR₀ hP₀ hgA hΩA
  -- move the graph off the cores and the pole of `B`
  let k : Fin B.link.numComponents ⊕ Unit → ℝ → SphereThree :=
    Sum.elim (fun i t => B.core i (t, 0)) fun _ _ => B.glue SphereThree.northPole
  have hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j) := by
    rintro (i | u)
    · exact fun t => (B.gluing.solid_localDiffeomorph i (t, 0)).contMDiffAt.comp t
        (ContDiff.contMDiff (f := fun t : ℝ => ((t, 0) : ℝ × ℂ)) (by fun_prop) t)
    · exact contMDiff_const
  have hK : IsClosed (⋃ j, range (k j)) := by
    refine isClosed_iUnion_of_finite fun j => ?_
    rcases j with i | u
    · show IsClosed (range fun t => B.core i (t, 0))
      have hp : Periodic (fun t => B.core i (t, 0)) 1 := fun t => B.gluing.solid_periodic i t 0
      rw [← hp.image_Icc one_pos 0]
      exact (isCompact_Icc.image (hk (.inl i)).continuous).isClosed
    · rw [show k (.inr u) = fun _ => B.glue SphereThree.northPole from rfl, range_const]
      exact isClosed_singleton
  set f := A.glue ∘ toSphereThree
  have hVo : IsOpen (toSphereThree ⁻¹' (f '' A.link.toLink.imageᶜ)) := by
    have := A.gluing.isOpenEmbedding_spatial.isOpen_range
    refine IsOpen.preimage continuous_toSphereThree ?_
    convert this using 1
    ext p
    exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e⟩, fun ⟨x, e⟩ => ⟨x, x.2, e⟩⟩
  have hG'V : G₀'.1.image ⊆ toSphereThree ⁻¹' (f '' A.link.toLink.imageᶜ) := fun x hx => by
    have him : G₀'.inSphere.image = toSphereThree '' G₀'.1.image := G₀'.1.image_map _ _ _
    have hx' : toSphereThree x ∈ (G₀'.sphereTriple θ₀).graph.image := him.ge (mem_image_of_mem _ hx)
    rw [← hR₀.carried.image_eq] at hx'
    exact image_mono (fun y hy hL => disjoint_left.1 hR₀.disjoint hL hy) hx'
  obtain ⟨h, hh, hd⟩ :=
    G₀'.exists_isIsotopicToIdIn_disjoint_sphere hk hK subset_rfl hVo hG'V
  obtain ⟨G, G', θ, hd₀, hd₁, himg, hiso', hproj, hisoL, hθ, hR⟩ := A.exists_move hθ₀ hR₀ hh
  have hP : G'.HasProjectiveStrand := hproj.2 hP₀
  suffices hmain : G.valueWithLoops A.link.toFramedLink ΩA = A.normalisation r * G'.value by
    rw [SpaceRibbonGraph.value_eq_value_of_isIsotopic hiso']
    refine Eq.trans ?_ hmain
    simp only [SpaceRibbonGraph.valueWithLoops, dif_pos hd₀, dif_pos hd₁]
    exact Finset.sum_congr rfl fun c _ => by
      rw [SpaceRibbonGraph.value_eq_value_of_isIsotopic (hisoL c)]
  have hoff : Disjoint G'.inSphere.image (⋃ j, range (k j)) := by
    rwa [SpaceRibbonGraph.inSphere, EmbeddedRibbonGraph.image_map, himg]
  have hBcore : ∀ i t, B.core i (t, 0) ∉ G'.inSphere.image := fun i t hm =>
    disjoint_left.1 hoff hm (mem_iUnion.2 ⟨.inl i, t, rfl⟩)
  have himS : G'.inSphere.image = toSphereThree '' G'.1.image := G'.1.image_map _ _ _
  obtain ⟨GB, hdB, hcB⟩ := SpaceRibbonGraph.exists_pullback B G'
    (fun i t => himS ▸ hBcore i t) (himS ▸ fun hm =>
      disjoint_left.1 hoff hm (mem_iUnion.2 ⟨.inr (), 0, rfl⟩))
  obtain ⟨gB, hRB⟩ := ColouredTriple.exists_isReadBy (X := G'.sphereTriple θ) B.gluing hdB hcB
  have hAcore : ∀ i t, A.core i (t, 0) ∉ G'.inSphere.image := fun i t hm => by
    have hm' : A.core i (t, 0) ∈ (G'.sphereTriple θ).graph.image := hm
    rw [← hR.carried.image_eq] at hm'
    obtain ⟨x, hx, e⟩ := hm'
    refine A.gluing.core_notMem i t ⟨toSphereThree x, fun ⟨y, hy, e'⟩ => ?_, e⟩
    exact disjoint_left.1 hR.disjoint (toSphereThree_injective e' ▸ hy) hx
  -- a loop of non-integral value
  let i₀ : Fin A.link.numComponents := ⟨0, Nat.pos_of_ne_zero hne⟩
  choose sA hsA hparA using fun i => A.exists_parallel_sign i
  choose sB hsB hparB using fun i => B.exists_parallel_sign i
  obtain ⟨z₀, y, hy, hgy⟩ := (hparA i₀ r G G' θ gA hR).exists
  have hy' : ∀ m : ℤ, θ (loopHomologyClass y) ≠ QuotientAddGroup.mk (m : ℂ) := fun m e => by
    refine hgA i₀ (sA i₀ * m) ?_
    rw [hgy, e, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    push_cast
    rfl
  obtain ⟨U, hdU, hU1, hUA, hUB, hUpole, hUy, nA, nB, hnB, hUn⟩ :=
    A.exists_auxiliaryKnot B G' θ hAcore hBcore y
  obtain ⟨UA, eA, hdUA, hLA, hUAc, hcarA⟩ := A.exists_pulledLink U hUA
    (fun j s => (hUpole j s).1) G G' hR.carried hdU
  obtain ⟨UB, eB, hdUB, hLB, hUBc, hcarB⟩ := B.exists_pulledLink U hUB
    (fun j s => (hUpole j s).2) GB G' hcB hdU
  have hU2 : UA.numComponents = 1 := (Fin.equiv_iff_eq.1 ⟨eA⟩).trans hU1
  choose αA hαA hgαA hΩαA using hΩA
  choose αB hgαB using fun i => QuotientAddGroup.mk_surjective (gB i)
  -- the formula for `A` on the graph with the knot coloured `V_u`, near `u = r ± 1`
  have key : ∀ u₀ : ℂ, (∃ m : ℤ, u₀ + r - 1 = 2 * m) →
      (G.withLoops UA.toFramedLink (fun _ => highestWeightModule r u₀) hdUA).valueWithLoops
          A.link.toFramedLink ΩA =
        A.normalisation r *
          (G'.withLoops U.toFramedLink (fun _ => highestWeightModule r u₀) hdU).value := by
    intro u₀ hu₀
    let kA : Fin A.link.numComponents → ℤ := fun i => sA i * nA i
    let kB : Fin B.link.numComponents → ℤ := fun i => sB i * nB i
    have hmain : ∀ᶠ u in 𝓝[≠] u₀,
        (G.withLoops UA.toFramedLink (fun _ => highestWeightModule r u) hdUA).valueWithLoops
            A.link.toFramedLink (fun i => kirbyColour r (αA i + kA i * (u - u₀))) =
          A.normalisation r *
            (G'.withLoops U.toFramedLink (fun _ => highestWeightModule r u) hdU).value := by
      have hA1 : ∀ᶠ u in 𝓝[≠] u₀, ∀ i (m : ℤ), αA i + kA i * (u - u₀) ≠ m :=
        eventually_all.2 fun i => eventually_ne_intCast_affine (Or.inr (hαA i)) u₀
      have hB1 : ∀ᶠ u in 𝓝[≠] u₀, ∀ i (m : ℤ), αB i + kB i * (u - u₀) ≠ m :=
        eventually_all.2 fun i => eventually_ne_intCast_affine (Or.inl
          (mul_ne_zero (by rcases hsB i with h | h <;> simp [h]) (hnB i))) u₀
      filter_upwards [hA1, hB1] with u huA huB
      set V := highestWeightModule r u
      obtain ⟨θu, hθu, hθuv⟩ := SpaceRibbonGraph.exists_class_addLoop G' θ hθ U hU1 hdU V
        (u + r - 1)
        (weightDegree_highestWeightModule_iff.2 rfl)
      obtain ⟨hnAu, hnBu⟩ := hUn V (u + r - 1) θu hθuv
      have hread : ∀ (P : SphereSurgery) (H : SpaceRibbonGraph r) (g : Fin P.link.numComponents →
          ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (α : Fin P.link.numComponents → ℂ)
          (n s : Fin P.link.numComponents → ℤ) (H₂ : SpaceRibbonGraph r),
          (G'.sphereTriple θ).IsReadBy P.link P.glue H g →
          (∀ i, (QuotientAddGroup.mk (α i) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g i) →
          (∀ i, ∀ (r : ℕ) [r.AtLeastTwo] (G G' : SpaceRibbonGraph r)
            (θ : singularHomology 1 ↥G'.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) g,
            (G'.sphereTriple θ).IsReadBy P.link P.glue G g → ∀ᶠ z in 𝓝[≠] (0 : ℂ),
              ∃ γ : C(Circle, ↥G'.inSphere.imageᶜ),
                (∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) : SphereThree) = P.core i (t, z)) ∧
                  g i = s i • θ (loopHomologyClass γ)) →
          (∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
            ∀ (γ : C(Circle, ↥(G'.withLoops U.toFramedLink (fun _ => V) hdU).inSphere.imageᶜ))
              (γ' : C(Circle, ↥G'.inSphere.imageᶜ)),
              (∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) : SphereThree) = P.core i (t, z)) →
              (∀ w, (γ' w : SphereThree) = γ w) →
              θu (loopHomologyClass γ) = θ (loopHomologyClass γ') +
                n i • (QuotientAddGroup.mk (u + r - 1) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
          Disjoint P.link.toLink.image H₂.1.image →
          EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) H₂.1
            (G'.withLoops U.toFramedLink (fun _ => V) hdU).inSphere →
          ((G'.withLoops U.toFramedLink (fun _ => V) hdU).sphereTriple θu).IsReadBy P.link P.glue H₂
            fun i => QuotientAddGroup.mk (α i + ((s i * n i : ℤ) : ℂ) * (u - u₀)) := by
        intro P H g α n s H₂ hH hgα hpar hn hdisj hcar
        obtain ⟨g₂, hR₂⟩ := ColouredTriple.exists_isReadBy (X :=
          (G'.withLoops U.toFramedLink (fun _ => V) hdU).sphereTriple θu) P.gluing hdisj hcar
        suffices hg₂ : g₂ = fun i => QuotientAddGroup.mk (α i + ((s i * n i : ℤ) : ℂ) * (u - u₀)) by
          exact hg₂ ▸ hR₂
        funext i
        obtain ⟨z, ⟨⟨γ, hγ, e₂⟩, γ₀, hγ₀, e₀⟩, hz⟩ :=
          (((hpar i r _ _ θu g₂ hR₂).and (hpar i r H G' θ g hH)).and (hn i)).exists
        have hval : ∀ w, (γ₀ w : SphereThree) = γ w := fun w => by
          obtain ⟨t, rfl⟩ := Circle.exp_surjective w
          simpa [mul_div_cancel₀] using (hγ₀ (t / (2 * Real.pi))).trans
            (hγ (t / (2 * Real.pi))).symm
        rw [e₂, hz γ γ₀ hγ hval]
        refine (zsmul_add _ _ _).trans ?_
        rw [← e₀, ← hgα i, ← mul_zsmul', ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
        obtain ⟨m, hm⟩ := hu₀
        refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-(s i * n i * m), ?_⟩)
        simp only [zsmul_eq_mul]
        push_cast
        linear_combination (((s i : ℂ) * n i)) * hm
      have hPu : (G'.withLoops U.toFramedLink (fun _ => V) hdU).HasProjectiveStrand :=
        SpaceRibbonGraph.hasProjectiveStrand_withLoops hP _ _ _
      have hdA₂ : Disjoint A.link.toLink.image (G.withLoops UA.toFramedLink (fun _ =>
        V) hdUA).1.image := by
        rw [SpaceRibbonGraph.image_withLoops, SpatialFramedLink.toFramedLink_image_eq]
        exact hLA.union_right hR.disjoint
      have hdB₂ : Disjoint B.link.toLink.image (GB.withLoops UB.toFramedLink (fun _ =>
        V) hdUB).1.image := by
        rw [SpaceRibbonGraph.image_withLoops, SpatialFramedLink.toFramedLink_image_eq]
        exact hLB.union_right hdB
      have hRA' := hread A G gA αA nA sA _ hR hgαA hparA hnAu hdA₂ (hcarA V)
      have hRB' := hread B GB gB αB nB sB _ hRB hgαB hparB hnBu hdB₂ (hcarB V)
      have hgen : ∀ (a : ℂ), (∀ m : ℤ, a ≠ m) → ∀ m : ℤ,
          (QuotientAddGroup.mk a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠
            QuotientAddGroup.mk (m : ℂ) := fun a ha m e => by
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 e)
        refine ha (m - 2 * k) ?_
        rw [zsmul_eq_mul] at hk
        push_cast
        linear_combination hk
      refine (hAB _ _ _ θu _ _ _ (fun i => kirbyColour r (αB i + kB i * (u - u₀))) hθu hPu hRA' hRB'
        (fun i => hgen _ (huA i)) (fun i => hgen _ (huB i)) (fun i => ⟨_, huA i, rfl, rfl⟩)
        (fun i => ⟨_, huB i, rfl, rfl⟩)).trans ?_
      rw [hB _ _ θu _ _ hθu hRB' hPu (fun i => hgen _ (huB i)) fun i => ⟨_, huB i, rfl, rfl⟩,
        ← mul_assoc]
      exact congrArg (· * _) hc
    have hcL := SpaceRibbonGraph.continuousAt_valueWithLoops_kirbyColour (G := G)
      (U := UA.toFramedLink) (L := A.link.toFramedLink)
      (by rw [A.link.toFramedLink_image_eq, UA.toFramedLink_image_eq]; exact hLA)
      (A.link.toFramedLink_image_eq.symm ▸ hR.disjoint) hdUA
      (fun u i => αA i + kA i * (u - u₀)) (u₀ := u₀) (fun i => by fun_prop)
      (fun i m => by simpa using hαA i m) (.inl (Nat.pos_of_ne_zero hne))
      (fun W hW a₀ h => G.continuousAt_value_withLoops W hW a₀ h)
    have hcR : ContinuousAt (fun u => A.normalisation r *
        (G'.withLoops U.toFramedLink (fun _ => highestWeightModule r u) hdU).value) u₀ :=
      continuousAt_const.mul ((G'.continuousAt_value_withLoops U.toFramedLink hdU
        (fun _ => u₀) (Or.inl hP)).comp (f := fun u _ => u) (continuous_pi fun _ =>
          continuous_id).continuousAt)
    have := tendsto_nhds_unique_of_eventuallyEq (hcL.tendsto.mono_left nhdsWithin_le_nhds)
      (hcR.tendsto.mono_left nhdsWithin_le_nhds) hmain
    refine Eq.trans (congrArg _ (funext fun i => ?_)) this
    simp [hΩαA i]
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (θ (loopHomologyClass y))
  have hfac : 1 - Complex.exp (2 * Real.pi * Complex.I * z) ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h).symm
    refine hy' m ?_
    rw [← hz]
    congr 1
    exact mul_left_cancel₀ Complex.two_pi_I_ne_zero (hm.trans (mul_comm _ _))
  let j₀ : Fin U.numComponents := ⟨0, hU1 ▸ Nat.one_pos⟩
  obtain ⟨γU, hγU⟩ : ∃ γ : C(Circle, ↥G'.inSphere.imageᶜ), ∀ t : ℝ,
      (γ (Circle.exp (2 * Real.pi * t)) : SphereThree) = toSphereThree (U.curve j₀ t) := by
    have hoff : ∀ t, toSphereThree (U.curve j₀ t) ∈ G'.inSphere.imageᶜ := fun t hm => by
      obtain ⟨x, hx, e⟩ := himS ▸ hm
      exact disjoint_left.1 hdU (U.toFramedLink_image_eq.symm ▸
        mem_iUnion.2 ⟨j₀, t, rfl⟩) (toSphereThree_injective e ▸ hx)
    obtain ⟨γ, hγ⟩ := exists_circleMap_of_periodic
      (f := fun t => (⟨_, hoff t⟩ : ↥G'.inSphere.imageᶜ))
      ((continuous_toSphereThree.comp (U.smooth j₀).continuous).subtype_mk _)
      (fun t => Subtype.ext (congrArg toSphereThree (U.periodic j₀ t)))
    exact ⟨γ, fun t => congrArg Subtype.val (hγ t)⟩
  have hzU : θ (loopHomologyClass γU) = QuotientAddGroup.mk z := (hUy j₀ γU hγU).trans hz.symm
  have hR' := hsub G' hP θ hθ U hU1 hdU j₀ γU hγU z hzU
  have hL' := SphereSurgery.valueWithLoops_sub hsub A G G' θ gA hθ hR
    (SpaceRibbonGraph.hasProjectiveStrand_of_isCarriedBy hR.carried hP) ΩA
    (fun i => ⟨αA i, hαA i, hgαA i, hΩαA i⟩) UA hU2 hdUA hLA (eA.symm j₀) γU z
    (fun t => by rw [hUAc, eA.apply_symm_apply]; exact hγU t) hzU
  rw [key _ ⟨r - 1, by push_cast; ring⟩, key _ ⟨r, by push_cast; ring⟩, ← mul_sub, hR'] at hL'
  refine mul_left_cancel₀ hfac ?_
  linear_combination -hL'

end Canon

end
