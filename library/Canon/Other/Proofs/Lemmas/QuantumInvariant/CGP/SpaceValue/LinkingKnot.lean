import Canon.Other.Proofs.Lemmas.Manifold.Graph.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.TurnParity
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.LinkingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AuxiliaryKnot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic

/-!
# A knot with given linking numbers

Beside a graph and a framed link a combination of the meridians of the link is the class of a loop,
and so of a knot. Its linking numbers with the link are the coefficients, and it may be chosen to
link each component of a second link and to miss finitely many points.

## Main results

* `Canon.exists_knot_linking_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Every class of a path connected space in degree one is the class of a loop. -/
private lemma exists_loop_of_class {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (w₀ : X)
    (c : singularHomology 1 X) : ∃ y : C(Circle, X), loopHomologyClass y = c := by
  obtain ⟨a, rfl⟩ := (EulerSpider.bijective_hurewiczHom (x := w₀)).2 c
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : Path w₀ w₀, FundamentalGroup.fromPath (.mk ℓ) = g := Quotient.exists_rep g
  obtain ⟨y', hy'⟩ := SpinBall.exists_continuousMap_circle (S := Unit)
    (⟨fun q => ℓ.extend (Int.fract q.2),
      (ContinuousOn.comp_fract'' ℓ.continuous_extend.continuousOn (by simp)).comp
        continuous_snd⟩ : C(Unit × ℝ, X))
    fun _ t => by show ℓ.extend (Int.fract (t + 1)) = ℓ.extend (Int.fract t); rw [Int.fract_add_one]
  let y : C(Circle, X) := y'.comp ⟨fun w => ((), w), by fun_prop⟩
  have hy : ∀ t : ℝ, y (Circle.exp (2 * π * t)) = ℓ.extend (Int.fract t) := fun t => hy' () t
  have h1 : y 1 = w₀ := (congrArg y (by simp)).trans ((hy 0).trans (by simp))
  have hl : (circlePath.map y.continuous).cast h1.symm h1.symm = ℓ :=
    Path.ext (funext fun t => by
      show y (Circle.exp (2 * π * t)) = ℓ t
      rw [hy]
      rcases eq_or_lt_of_le t.2.2 with h | h
      · rw [show t = 1 from Subtype.ext h]
        simp
      · rw [Int.fract_eq_self.2 ⟨t.2.1, h⟩, Path.extend_apply _ t.2])
  refine ⟨y, ?_⟩
  have hcl : ∀ {a : X} (e : y 1 = a),
      hurewiczHom a (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((circlePath.map y.continuous).cast e.symm e.symm)))) = loopHomologyClass y := by
    rintro a rfl
    rfl
  rw [← hcl h1, hl]

variable {r : ℕ} [r.AtLeastTwo]

/-- Some knot off a graph, a framed link, a second link and finitely many points has given linking
numbers with the framed link, links each component of the second, and in the complement of the
graph and the framed link has the class of that combination of the meridians of the framed
link. -/
theorem exists_knot_linking_eq (G : SpaceRibbonGraph r) (F : SpatialFramedLink) (M : Link)
    (hd : Disjoint F.toLink.image G.1.image) (hM : Disjoint M.image (F.toLink.image ∪ G.1.image))
    (p : Set (EuclideanSpace ℝ (Fin 3))) (hp : p.Finite) (a : Fin F.numComponents → ℤ) :
    ∃ U : SpatialFramedLink, U.numComponents = 1 ∧
      Disjoint U.toLink.image (M.image ∪ F.toLink.image ∪ G.1.image ∪ p) ∧
      ∀ j : Fin U.numComponents,
        (∀ i, ∃ h : AreDisjointLoops (U.curve j) (M.curve i), linkingNumber h ≠ 0) ∧
        (∀ i, ∃ h : AreDisjointLoops (U.curve j) (F.curve i), linkingNumber h = a i) ∧
        ∀ (A : Type) [AddCommGroup A] (χ : singularHomology 1 ↥(F.toLink.image ∪ G.1.image)ᶜ →+ A)
          (γ : C(Circle, ↥(F.toLink.image ∪ G.1.image)ᶜ))
          (μ : Fin F.numComponents → C(Circle, ↥(F.toLink.image ∪ G.1.image)ᶜ)),
          (∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 3)) = U.curve j t) →
          (∀ i, IsMeridianLoop (standardOrientation 3) (F.toLink.image ∪ G.1.image) (F.curve i)
            univ (μ i)) →
          χ (loopHomologyClass γ) = ∑ i, a i • χ (loopHomologyClass (μ i)) := by
  classical
  set K : Set E3 := F.toLink.image ∪ G.1.image
  set q : Set E3 := p \ (M.image ∪ K)
  have hq : q.Finite := hp.subset sdiff_subset
  have hGc : IsClosed G.1.image := G.1.isCompact_image.isClosed
  set O : Set E3 := (K ∪ q)ᶜ
  have hO : IsOpen O :=
    ((F.toLink.isCompact_image.isClosed.union hGc).union hq.isClosed).isOpen_compl
  -- the open set is path connected
  have hOc : IsPathConnected O := by
    have hFG : IsPathConnected (G.1.imageᶜ \ F.toLink.image) :=
      F.toLink.isPathConnected_sdiff_image hGc.isOpen_compl G.1.isPathConnected_compl_image
    have e : O = (G.1.imageᶜ \ F.toLink.image) \ q := by
      rw [Set.sdiff_eq, Set.sdiff_eq, ← compl_union, ← compl_union, union_comm G.1.image]
    rw [e]
    have ho : IsOpen ((G.1.imageᶜ \ F.toLink.image) \ q) := e ▸ hO
    refine ho.isConnected_iff_isPathConnected.1 ⟨?_, ?_⟩
    · exact (infinite_of_mem_nhds _ ((hGc.isOpen_compl.sdiff F.toLink.isCompact_image.isClosed
        ).mem_nhds hFG.nonempty.some_mem)).sdiff hq |>.nonempty
    · have : Countable q := hq.countable.to_subtype
      exact isPreconnected_diff_of_subset_curveImages (I := 𝓡 3)
        (γ := fun (x : q) (_ : ℝ) => (x : E3))
        (s := fun _ => univ) (by simp) (hGc.isOpen_compl.sdiff F.toLink.isCompact_image.isClosed)
        hFG.isConnected.isPreconnected (fun _ _ _ => contMDiffAt_const) hq.isClosed
        fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, trivial, rfl⟩
  have hMO : ∀ i, M.curve i 0 ∈ O := fun i h => by
    have hm : M.curve i 0 ∈ M.image := mem_iUnion.2 ⟨i, 0, rfl⟩
    exact h.elim (disjoint_left.1 hM hm) fun hx => hx.2 (.inl hm)
  -- meridians of the framed link off all the rest
  obtain ⟨τ, hτ⟩ := F.exists_hasTubeFramings
  set C : Set E3 := G.1.image ∪ (M.image ∪ q)
  have hC : IsClosed C := hGc.union (M.isCompact_image.isClosed.union hq.isClosed)
  have hFC : Disjoint F.toLink.image C := disjoint_union_right.2 ⟨hd, disjoint_union_right.2
    ⟨(hM.mono_right subset_union_left).symm, disjoint_left.2 fun x hx hxq =>
      hxq.2 (.inr (.inl hx))⟩⟩
  choose ν hν using hτ.1.exists_isMeridianLoop_union hC hFC
  have hνO : ∀ i w, (ν i w : E3) ∈ O \ M.image := fun i w => by
    have h := (ν i w).2
    simp only [C, mem_compl_iff, mem_union, not_or] at h
    simp only [O, K, mem_sdiff, mem_compl_iff, mem_union, not_or]
    tauto
  let W : TopologicalSpace.Opens E3 := ⟨O \ M.image, hO.sdiff M.isCompact_image.isClosed⟩
  have : PathConnectedSpace W :=
    isPathConnected_iff_pathConnectedSpace.1 (M.isPathConnected_sdiff_image hO hOc)
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  let νW : Fin F.numComponents → C(Circle, W) := fun i =>
    ⟨fun w => ⟨ν i w, hνO i w⟩, (continuous_subtype_val.comp (ν i).continuous).subtype_mk _⟩
  obtain ⟨y, hy⟩ := exists_loop_of_class w₀ (∑ i, a i • loopHomologyClass (νW i))
  let ιO : C(W, ↥O) := ⟨fun z => ⟨z, z.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨U, hUn, hUO, hU⟩ :=
    exists_knot_linking_ne_zero hO hOc M hMO (ιO.comp y) fun w => (y w).2.2
  have hUF : ∀ j i t s, U.curve j t ≠ F.curve i s := fun j i t s e =>
    (hUO (mem_iUnion.2 ⟨j, t, rfl⟩)).1 (.inl (.inl (mem_iUnion.2 ⟨i, s, e.symm⟩)))
  refine ⟨U, hUn, disjoint_left.2 fun x hx hb => ?_, fun j => ⟨(hU j).1, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hUO hx
    simp only [O, q, K, mem_compl_iff, mem_union, mem_sdiff, not_or, not_and] at h1
    simp only [mem_union] at hb
    tauto
  -- the class of the knot in the complement of a part of what it misses
  have hsum : ∀ {S : Set E3} (h : O ⊆ S) (γ : C(Circle, ↥S)),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : E3) = U.curve j t) →
      ∀ {A : Type} [AddCommGroup A] (χ : singularHomology 1 ↥S →+ A),
        χ (loopHomologyClass γ) = ∑ i, a i • χ (loopHomologyClass
          ((ContinuousMap.inclusion h).comp (ιO.comp (νW i)))) := fun {S} h γ hγ {A} _ χ => by
    have hmem : ∀ w, (γ w : E3) ∈ O := fun w => by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
      rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, hγ]
      exact (hUO (mem_iUnion.2 ⟨j, _, rfl⟩)).1
    let u : C(Circle, ↥O) :=
      ⟨fun w => ⟨γ w, hmem w⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    have hu : (ContinuousMap.inclusion h).comp u = γ := ContinuousMap.ext fun w => rfl
    have hu' := (hU j).2 u fun t => by rw [← hγ t, ← hu]; rfl
    rw [← hu, ← singularHomologyMap_loopHomologyClass, hu', ← singularHomologyMap_loopHomologyClass,
      hy, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul, singularHomologyMap_loopHomologyClass,
      singularHomologyMap_loopHomologyClass]
  have hmer : ∀ i {S : Set E3}, F.toLink.image ⊆ S → S ⊆ F.toLink.image ∪ C →
      ∀ γ : C(Circle, ↥Sᶜ), (∀ w, (γ w : E3) = ν i w) →
        IsMeridianLoop (standardOrientation 3) S (F.curve i) univ γ := fun i S hFS hSC γ hγ => by
    obtain ⟨φ, h1, h2, h3, h4, ⟨s, hs, hsc, hsa⟩, h6⟩ := hν i
    refine ⟨φ, h1, h2, h3, fun x => ⟨fun h => (h4 x).1 (hSC h), fun h => hFS ?_⟩,
      ⟨s, hs, hsc, hsa⟩, fun w => (hγ w).trans (h6 w)⟩
    rw [show x = !₂[0, 0, x 2] by ext k; fin_cases k <;> simp [h.1, h.2], (hsa _).2]
    exact mem_iUnion.2 ⟨i, _, rfl⟩
  refine ⟨fun i => ?_, fun A _ χ γ μ hγ hμ => ?_⟩
  · have hdl : AreDisjointLoops (U.curve j) (F.curve i) :=
      ⟨(U.smooth j).of_le (by simp), (F.smooth i).of_le (by simp), U.periodic j, F.periodic i,
        fun t s => hUF j i t s⟩
    refine ⟨hdl, ?_⟩
    have hOF : O ⊆ F.toLink.complement := fun x hx h => hx (.inl (.inl h))
    obtain ⟨χ, hχ⟩ := F.toLink.exists_hom_linkingNumber i
    obtain ⟨u, hu⟩ := SpinBall.exists_continuousMap_circle (S := Unit)
      (⟨fun b => ⟨U.curve j b.2, fun h => by
          obtain ⟨i, s, e⟩ := mem_iUnion.1 h
          exact hUF j i _ s e.symm⟩,
        ((U.smooth j).continuous.comp continuous_snd).subtype_mk _⟩ :
          C(Unit × ℝ, ↥F.toLink.complement))
      fun _ t => Subtype.ext (U.periodic j t)
    let γ : C(Circle, ↥F.toLink.complement) := u.comp ⟨fun w => ((), w), by fun_prop⟩
    have hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : E3) = U.curve j t := fun t =>
      congrArg Subtype.val (hu () t)
    have h := hsum hOF γ hγ (χ.comp (singularHomologyMap 1 F.toLink.complementMap))
    simp only [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass] at h
    rw [hχ γ _ hdl hγ] at h
    have hk : ∀ k, χ (loopHomologyClass (F.toLink.complementMap.comp
        ((ContinuousMap.inclusion hOF).comp (ιO.comp (νW k))))) = if k = i then 1 else 0 := by
      intro k
      have hk' := hmer k subset_rfl subset_union_left
        ((ContinuousMap.inclusion hOF).comp (ιO.comp (νW k))) fun w => rfl
      rw [hχ _ _ (F.toLink.areDisjointLoops_of_isMeridianLoop hk' i) fun t => rfl,
        Link.linkingNumber_isMeridianLoop hk' i]
      simp only [eq_comm]
    simpa [hk] using h
  · rw [hsum (fun x hx h => hx (.inl h)) γ hγ χ]
    refine Finset.sum_congr rfl fun i _ => congrArg (a i • χ ·) ?_
    exact hτ.1.loopHomologyClass_eq hGc hd
      (hmer i subset_union_left (union_subset_union_right _ subset_union_left) _ fun w => rfl)
      (hμ i)

end Canon

end
