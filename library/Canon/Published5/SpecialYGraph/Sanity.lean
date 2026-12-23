/-
Tests for special leaves and for Y-graphs with three special leaves.
-/
import Canon.Lemmas.Checks.Clasper.MirrorTubes
import Canon.Lemmas.Clasper.SeparatedY
import Canon.Lemmas.Clasper.TwistedYHomology
import Canon.Lemmas.Published5.SpecialYGraph.LinkedLeaf
import Canon.Manifold3.OrientedSurgery.Sanity
import Canon.Models.Published5.SpecialYGraph.HandleLeaf
import Canon.Published5.SpecialYGraph

/-!
# Tests for Y-graphs with three special leaves

* The Y-clasper whose three leaves carry one twist is an example, in every oriented 3-manifold into
  which the model space embeds.  Surgery on it in the 3-sphere gives a homology sphere which is not
  simply connected.
* A flat leaf in space is not special, and the framing of a special leaf in space is determined: it
  is the linking number of the core of the leaf with a copy pushed off the leaf.
* The core of a special leaf in space is not linked with the other pieces of the clasper; so a leaf
  with one twist is not special when another leaf goes around it.
* A leaf with one twist around a knot that bounds a torus with one hole, but no disc, is not
  special.
* The framings change their signs with the orientation of the manifold.
-/

namespace Published5.SpecialYGraphSanity

open Set Published5.SpecialLeaf Clasper FiniteTypeFoundations Checks.MirrorTubes
open scoped Manifold ContDiff

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Property. A Y-graph with special leaves has one node and three leaves, and each of its leaves is
special with framing `1` or `-1`. -/
theorem isSpecialLeaf_or {G : GraphClasper o (∅ : Set M)} {ε : Fin G.numLeaves → ℤˣ}
    (h : IsSpecialYGraph G ε) : G.numNodes = 1 ∧ G.numLeaves = 3 ∧
      ∀ l, IsSpecialLeaf G l 1 ∨ IsSpecialLeaf G l (-1) :=
  ⟨h.1.1, h.1.2.1, fun l => (Int.units_eq_one_or (ε l)).imp
    (fun e : ε l = 1 => e ▸ h.2 l) fun e : ε l = -1 => e ▸ h.2 l⟩

/-- Degenerate case. The empty graph clasper has no leaf that is not special, but it is not a
Y-graph. -/
theorem not_isSpecialYGraph_empty (ε : Fin (GraphClasper.empty o (∅ : Set M)).numLeaves → ℤˣ) :
    ¬ IsSpecialYGraph (GraphClasper.empty o (∅ : Set M)) ε := fun h => zero_ne_one h.1.1

/-- Property. With the opposite orientation of the manifold, the framings of the special leaves have
the opposite signs. -/
theorem isSpecialYGraph_mirror_iff {G : GraphClasper o (∅ : Set M)} {ε : Fin G.numLeaves → ℤˣ} :
    IsSpecialYGraph (mirror G) (-ε) ↔ IsSpecialYGraph G ε := by
  refine and_congr Iff.rfl (forall_congr' fun l => ?_)
  have hreal (K : Knot.Link (𝓡 3) M 1) (T : Knot.Tube K) (t s : ℝ) :
      T.conj 0 (t, (s : ℂ)) = T 0 (t, (s : ℂ)) :=
    congrArg (fun w : ℂ => T 0 (t, w)) (Complex.conj_ofReal s)
  constructor <;> rintro ⟨K, T, D, h1, h2, h3, h4, h5⟩ <;>
    refine ⟨K, T.conj, D, fun t s hs => hreal K T t s ▸ h1 t s hs, h2, ?_, ?_, h5⟩
  · rw [← Manifold.Orientation.neg_neg o]
    exact (Manifold3.OrientedSurgerySanity.conj_preservesOrientation_neg_iff _ T).2 h3
  · exact (T.hasFraming_conj_iff 0 _).2 h4
  · exact (Manifold3.OrientedSurgerySanity.conj_preservesOrientation_neg_iff _ T).2 h3
  · exact (T.hasFraming_conj_iff 0 _).2 ((neg_neg ((ε l : ℤˣ) : ℤ)).symm ▸ h4)

variable [T2Space M] {j : ℝ × ℂ → M}

/-- Example. The Y-clasper whose three leaves carry one twist has special leaves, all of framing
`1`, in every oriented 3-manifold in which it is placed by an orientation preserving embedding. -/
theorem isSpecialYGraph_map_twistedYModel (hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ j)
    (hji : Function.Injective j) (hjo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves o j)
    (hint : ∀ x, j x ∈ (𝓡 3).interior M) (hγ : ∀ x, j x ∈ (∅ : Set M) ↔ x ∈ (∅ : Set (ℝ × ℂ))) :
    IsSpecialYGraph (twistedYModel.map o ∅ j hj hji hjo hint hγ) fun _ => 1 := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, fun (l : Fin 3) => ?_⟩
  · rw [GraphClasper.carrier_map]
    exact isConnected_twistedYModel_carrier.image _ hj.continuous.continuousOn
  · obtain ⟨K, T, D, h1, -, h2, h3, h4, h5, h6, h7⟩ := exists_twistedKnot hj hji hjo l
    refine ⟨K, T, D, h1, ⟨0, l, h2⟩, h3, h4, h5, h6, ?_⟩
    rw [GraphClasper.carrier_map, carrier_twistedYModel]
    exact h7

end General

/-- Example. The Y-clasper of the 3-sphere whose three leaves carry one twist. -/
theorem isSpecialYGraph_twistedY : IsSpecialYGraph twistedY fun _ => 1 :=
  isSpecialYGraph_map_twistedYModel contMDiff_modelToSphere injective_modelToSphere
    preserves_modelToSphere (fun x => by rw [ModelWithCorners.interior_eq_univ]; trivial)
    fun _ => Iff.rfl

/-- Consequence. Surgery on a Y-graph with special leaves in the 3-sphere can give a homology sphere
that is not simply connected. -/
theorem exists_homologySphere : ∃ (G : GraphClasper (Manifold.sphereOrientation 3)
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (P : BordismB.ClosedOrientedManifold 3), (∃ ε, IsSpecialYGraph G ε) ∧
      G.IsSurgeryResult P.orientation ∧ Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier ∧
        ¬ SimplyConnectedSpace P.carrier := by
  obtain ⟨N, c, e, L, T, hT, hs, hr⟩ := exists_isSurgeryResult_twistedY
  exact ⟨twistedY, N, ⟨_, isSpecialYGraph_twistedY⟩, hr,
    (hr.isIntegralHomologySphere_iff isConnected_twistedY_carrier isAllowable_twistedY).1
      HomologySphere.isIntegralHomologySphere_unitSphere,
    not_simplyConnectedSpace_of_isOrientedDehnSurgery_twistedY isDiscCompression_discCompress hT hs⟩

/-! ### Claspers in Euclidean space -/

section Space

variable {G : GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set (EuclideanSpace ℝ (Fin 3)))}
  {l : Fin G.numLeaves} {ε : ℤˣ}
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
  {twist : Fin G.numEdges → Bool}
  {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- Value. The core of a special leaf of framing `ε`, in any star chart of the leaf, has linking
number `ε` with its copy at height `1 / 2`, as the Gauss linking integral shows. -/
theorem linkingIntegral_core (hs : IsSpecialLeaf G l ε) (h : IsAtlas
      (Manifold.Orientation.euclidean 3) ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ) :
    Knot.linkingIntegral (chartCircle (χ (Sum.inl l)) (1 / 2)) (chartCircle (χ (Sum.inl l)) 0) =
      4 * Real.pi * (ε : ℤ) := by
  obtain ⟨K, T, D, hband, -, hTo, hfr, -⟩ := hs
  obtain ⟨a, -, ha, -⟩ := exists_winding h hband hTo hfr
  exact ha

/-- Property. The framing of a special leaf is determined by the leaf. -/
theorem eq_of_isSpecialLeaf {ε' : ℤˣ} (h : IsSpecialLeaf G l ε) (h' : IsSpecialLeaf G l ε') :
    ε = ε' := by
  obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
  have h1 := (linkingIntegral_core h hχ).symm.trans (linkingIntegral_core h' hχ)
  have h2 := mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) h1
  exact Units.ext (by exact_mod_cast h2)

/-- Property. The core of a special leaf has linking number `0` with every closed curve on the other
pieces of the clasper. -/
theorem linkingIntegral_core_eq_zero (hs : IsSpecialLeaf G l ε)
    (h : IsAtlas (Manifold.Orientation.euclidean 3) ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ)
    (hp : Function.Periodic γ (2 * Real.pi)) (hmem : ∀ t, γ t ∈ G.carrier \ G.leaf l) :
    Knot.linkingIntegral γ (chartCircle (χ (Sum.inl l)) 0) = 0 := by
  obtain ⟨K, T, D, hband, -, hTo, hfr, hKD, hD, hDG⟩ := hs
  obtain ⟨a, ha0, -, ha⟩ := exists_winding h hband hTo hfr
  have h1 := linkingIntegral_eq_zero_of_isOfType hD hγ hp
    (fun t ht => (hmem t).2 (hDG ⟨ht, (hmem t).1⟩)) ((K.contDiff 0).of_le ENat.LEInfty.out)
    (K.periodic 0) fun t => hKD.carrier_subset (mem_iUnion.2 ⟨0, t, rfl⟩)
  rw [ha γ hγ hp fun t => (hmem t).2] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Int.cast_ne_zero.2 ha0)

/-- Non-example. No leaf of a Y-clasper in a plane is special: the annulus has framing `0`. -/
theorem not_isSpecialLeaf_separatedY {m : ℕ} (v : Fin m) (l : Fin (separatedY v).numLeaves)
    (ε : ℤˣ) : ¬ IsSpecialLeaf (separatedY v) l ε := by
  rintro ⟨K, T, D, hband, -, -, hfr, -⟩
  have h : ∀ x ∈ (separatedY v).leaf l, x 0 = (v : ℕ) := fun x hx =>
    apply_zero_of_mem_separatedY (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨l, hx⟩))))
  rw [T.hasFraming_iff_linkingIntegral, linkingIntegral_eq_zero
    ((K.contDiff 0).differentiable (by simp)) (((T.parallel 0).contDiff 0).differentiable (by simp))
    (v := (v : ℕ)) (fun t => ?_) fun t => ?_] at hfr
  · refine mul_ne_zero (mul_ne_zero (by positivity) ?_) (Int.cast_ne_zero.2 ε.ne_zero) hfr.symm
    exact fun h0 => T.coreFrameDet_ne_zero 0 (Real.sign_eq_zero_iff.1 h0)
  · rw [← T.core]
    exact h _ (by simpa using hband t 0 (by simp))
  · exact h (T 0 (t, 1)) (by simpa using hband t 1 (by simp))

/-- Non-example. A Y-clasper in a plane has no special leaves. -/
theorem not_isSpecialYGraph_separatedY {m : ℕ} (v : Fin m)
    (ε : Fin (separatedY v).numLeaves → ℤˣ) : ¬ IsSpecialYGraph (separatedY v) ε := fun h =>
  not_isSpecialLeaf_separatedY v (0 : Fin 3) _ (h.2 (0 : Fin 3))

/-- Example. The Y-clasper of Euclidean 3-space whose three leaves carry one twist has special
leaves of framing `1`, and it is not a Y-graph with special leaves of any other framings. -/
theorem isSpecialYGraph_spaceY_iff (ε : Fin 3 → ℤˣ) : IsSpecialYGraph spaceY ε ↔ ε = 1 := by
  have h1 : IsSpecialYGraph spaceY fun _ => 1 := isSpecialYGraph_map_twistedYModel
    modelToEuclidean.contDiff.contMDiff modelToEuclidean.injective preserves_modelToEuclidean
    (fun _ => by rw [ModelWithCorners.interior_eq_univ]; trivial) fun _ => Iff.rfl
  exact ⟨fun h => funext fun l => eq_of_isSpecialLeaf (h.2 l) (h1.2 l), fun h => h ▸ h1⟩

/-- Non-example. A leaf with one twist is not special if a leaf of another Y-clasper goes around it,
although its core bounds a disc. -/
theorem not_isSpecialLeaf_linkedY (ε : ℤˣ) : ¬ IsSpecialLeaf linkedY (0 : Fin 6) ε := fun hs => by
  obtain ⟨ends, twist, χ, h⟩ := linkedY.exists_atlas'
  obtain ⟨K, T, -, hband, hK, -, hTo, hfr, -⟩ := exists_twistedKnot
    modelToEuclidean.contDiff.contMDiff modelToEuclidean.injective preserves_modelToEuclidean 0
  obtain ⟨a, -, -, ha⟩ := exists_winding (l := (0 : Fin 6)) (ε := 1) h
    (fun t s hs => linkedY_leaf_zero ▸ hband t s hs) hTo hfr
  obtain ⟨σ, hσ, h1⟩ := exists_linkingIntegral_ring hK
  have hγ : ContDiff ℝ 1 fun t : ℝ => ringDisc (Complex.exp (t * Complex.I)) :=
    contDiff_ringDisc.comp (Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hp : Function.Periodic (fun t : ℝ => ringDisc (Complex.exp (t * Complex.I)))
      (2 * Real.pi) := fun t => by
    simp [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
  have hmem (t : ℝ) := ringDisc_mem (Complex.norm_exp_ofReal_mul_I t)
  have h2 := ha _ hγ hp fun t => (hmem t).2
  rw [linkingIntegral_core_eq_zero hs h hγ hp hmem, mul_zero, Knot.linkingIntegral_symm hγ
    ((K.contDiff 0).of_le ENat.LEInfty.out) fun s t hst => (hmem s).2 ?_, h1] at h2
  · rcases hσ with rfl | rfl <;> simp [Real.pi_ne_zero] at h2
  · rw [hst, linkedY_leaf_zero, ← T.core, ← Complex.ofReal_zero]
    exact hband t 0 ⟨le_rfl, zero_le_one⟩

end Space

/-- Non-example. A leaf with one twist is not special if its core bounds a torus with one hole but
no disc.  Here the leaf runs around the unit circle in the complement of a handcuff graph. -/
theorem not_isSpecialLeaf_handleY (ε : ℤˣ) : ¬ IsSpecialLeaf handleY (0 : Fin 3) ε := by
  rintro ⟨K, T, D, hband, -, hTo, hfr, hKD, hD, -⟩
  exact not_isOfType_of_handleY hband hTo hfr
    (fun t => hKD.carrier_subset (mem_iUnion.2 ⟨0, t, rfl⟩)) hD

end Published5.SpecialYGraphSanity
