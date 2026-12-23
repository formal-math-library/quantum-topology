import Canon.Other.Proofs.Lemmas.Analysis.TangentSpan
import Canon.Other.Proofs.TQFT.Extended.Submanifold

/-!
# Diffeomorphisms of signed submanifolds relative to an end

A signed map between signed submanifolds is a smooth map whose differential carries signed frames
to frames of the same sign. Two signed submanifolds of `V` are diffeomorphic relative to `F` if
there is a pair of mutually inverse signed maps between them fixing their points in `F`.

## Main definitions

* `SignedSubmanifold.IsSignedMap f M N`: `f` is a signed map from `M` to `N`.
* `SignedSubmanifold.IsDiffeomorphicRel F M N`: `M` and `N` are diffeomorphic relative to `F`.
-/

open Set Filter Topology
open scoped ContDiff

namespace Canon.SignedSubmanifold

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W] {ε : Type*} [InvolutiveNeg ε]
  {d : ℕ}

/-- `f` is a signed map from `M` to `N`: it maps the carrier into the carrier, is smooth on it,
and its differential within the carrier takes each tangent frame to a frame of the same sign. For
`ε = ℤˣ` these are the orientation-preserving immersions, for a one-point `ε` the immersions.

-/
def IsSignedMap (f : V → V') (M : SignedSubmanifold ε d V) (N : SignedSubmanifold ε d V') :
    Prop :=
  MapsTo f M.carrier N.carrier ∧ ContDiffOn ℝ ∞ f M.carrier ∧
    ∀ p v a, M.HasSign p v a → N.HasSign (f p) (fderivWithin ℝ f M.carrier p ∘ v) a

variable {M M' : SignedSubmanifold ε d V} {N N' : SignedSubmanifold ε d V'}
  {P : SignedSubmanifold ε d W} {f f' : V → V'} {g : V' → W}

theorem IsSignedMap.differentiableWithinAt (hf : IsSignedMap f M N) {p : V}
    (hp : p ∈ M.carrier) : DifferentiableWithinAt ℝ f M.carrier p :=
  (hf.2.1 p hp).differentiableWithinAt (by simp)

theorem isSignedMap_id (M : SignedSubmanifold ε d V) : IsSignedMap id M M := by
  refine ⟨mapsTo_id _, contDiffOn_id, fun p v a h => ?_⟩
  convert h using 2
  · exact rfl
  · funext i
    exact fderivWithin_apply_of_eventuallyEq_id EventuallyEq.rfl rfl
      ((M.isTangentFrame h).2.2 i)

theorem IsSignedMap.comp (hg : IsSignedMap g N P) (hf : IsSignedMap f M N) :
    IsSignedMap (g ∘ f) M P := by
  refine ⟨hg.1.comp hf.1, hg.2.1.comp hf.2.1 hf.1, fun p v a h => ?_⟩
  have hp := (M.isTangentFrame h).1
  have he : fderivWithin ℝ (g ∘ f) M.carrier p ∘ v =
      fderivWithin ℝ g N.carrier (f p) ∘ (fderivWithin ℝ f M.carrier p ∘ v) :=
    funext fun i => fderivWithin_comp_apply (hg.differentiableWithinAt (hf.1 hp))
      (hf.differentiableWithinAt hp) hf.1 ((M.isTangentFrame h).2.2 i)
  rw [he]
  exact hg.2.2 _ _ a (hf.2.2 p v a h)

/-- Being a signed map is local. -/
theorem IsSignedMap.of_local (hmaps : MapsTo f M.carrier N.carrier)
    (h : ∀ p ∈ M.carrier, ∃ (M' : SignedSubmanifold ε d V) (N' : SignedSubmanifold ε d V')
      (f' : V → V'), IsSignedMap f' M' N' ∧
        (∀ᶠ q in 𝓝 p, (q ∈ M.carrier ↔ q ∈ M'.carrier) ∧
          (∀ v a, M.HasSign q v a ↔ M'.HasSign q v a) ∧ (q ∈ M.carrier → f q = f' q)) ∧
        ∀ v a, N'.HasSign (f p) v a → N.HasSign (f p) v a) :
    IsSignedMap f M N := by
  have key : ∀ p ∈ M.carrier, ∀ (M' : SignedSubmanifold ε d V) (f' : V → V'),
      (∀ᶠ q in 𝓝 p, (q ∈ M.carrier ↔ q ∈ M'.carrier) ∧
          (∀ v a, M.HasSign q v a ↔ M'.HasSign q v a) ∧ (q ∈ M.carrier → f q = f' q)) →
        M.carrier =ᶠ[𝓝 p] M'.carrier ∧ f =ᶠ[𝓝[M.carrier] p] f' := fun p _ M' f' hev =>
    ⟨eventuallyEq_set.2 (hev.mono fun _ h => h.1),
      eventually_nhdsWithin_iff.2 (hev.mono fun _ h => h.2.2)⟩
  refine ⟨hmaps, fun p hp => ?_, fun p v a hv => ?_⟩
  · obtain ⟨M', N', f', hf', hev, -⟩ := h p hp
    obtain ⟨hset, heq⟩ := key p hp M' f' hev
    exact ((hf'.2.1 p (hev.self_of_nhds.1.1 hp)).congr_set hset.symm).congr_of_eventuallyEq_of_mem
      heq hp
  · have hp := (M.isTangentFrame hv).1
    obtain ⟨M', N', f', hf', hev, hN⟩ := h p hp
    obtain ⟨hset, heq⟩ := key p hp M' f' hev
    have hfp : f p = f' p := hev.self_of_nhds.2.2 hp
    refine hN _ _ ?_
    rw [heq.fderivWithin_eq hfp, fderivWithin_congr_set hset, hfp]
    exact hf'.2.2 p v a ((hev.self_of_nhds.2.1 v a).1 hv)

theorem fderivWithin_toFun_apply (G : Retractable V V') (hM : M.carrier ⊆ G.source) {p : V}
    (hp : p ∈ M.carrier) {w : V} (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ M.carrier p)) :
    fderivWithin ℝ G.toFun M.carrier p w = fderiv ℝ G.toFun p w :=
  HasFDerivWithinAt.fderivWithin_apply (G.hasFDerivAt (hM hp)).hasFDerivWithinAt hw

/-- The map of a retractable map is a signed map onto the image. -/
theorem isSignedMap_map (G : Retractable V V') (hM : M.carrier ⊆ G.source) :
    IsSignedMap G.toFun M (M.map G hM) := by
  refine ⟨fun p hp => mem_image_of_mem _ hp, G.contDiffOn_toFun.mono hM, fun p v a h => ?_⟩
  have hv := M.isTangentFrame h
  have he : fderivWithin ℝ G.toFun M.carrier p ∘ v = fderiv ℝ G.toFun p ∘ v :=
    funext fun i => fderivWithin_toFun_apply G hM hv.1 (hv.2.2 i)
  have hback : fderiv ℝ G.invFun (G.toFun p) ∘ (fderiv ℝ G.toFun p ∘ v) = v :=
    funext fun i => G.fderiv_inv_fderiv (hM hv.1) (v i)
  rw [he]
  refine ⟨p, hv.1, rfl, (G.isTangentFrame_iff hM hv.1).2 ⟨?_, ?_⟩, ?_⟩ <;> rw [hback]
  exacts [hv, h]

/-- The left inverse of a retractable map is a signed map back from the image. -/
theorem isSignedMap_map_inv (G : Retractable V V') (hM : M.carrier ⊆ G.source) :
    IsSignedMap G.invFun (M.map G hM) M := by
  refine ⟨?_, G.contDiffOn_invFun.mono ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rwa [G.left_inv x (hM hx)]
  · rintro _ ⟨x, hx, rfl⟩
    exact G.map_source x (hM hx)
  · rintro _ v a ⟨x, hx, rfl, hv, h⟩
    rw [G.left_inv x (hM hx)]
    convert h using 1
    funext i
    exact HasFDerivWithinAt.fderivWithin_apply
      (G.hasFDerivAt_inv (G.map_source x (hM hx))).hasFDerivWithinAt (hv.2.2 i)

/-- `M` and `N` are diffeomorphic relative to `F`: there are mutually inverse signed maps between
them which fix the points of `M` and of `N` that lie in `F`. For `ε = ℤˣ` the diffeomorphism
preserves orientations.

-/
def IsDiffeomorphicRel (F : Set V) (M N : SignedSubmanifold ε d V) : Prop :=
  ∃ f g : V → V, IsSignedMap f M N ∧ IsSignedMap g N M ∧ LeftInvOn g f M.carrier ∧
    LeftInvOn f g N.carrier ∧ EqOn f id (M.carrier ∩ F) ∧ EqOn g id (N.carrier ∩ F)

variable {F F' : Set V} {L : SignedSubmanifold ε d V}

theorem IsDiffeomorphicRel.refl (F : Set V) (M : SignedSubmanifold ε d V) :
    IsDiffeomorphicRel F M M :=
  ⟨id, id, isSignedMap_id M, isSignedMap_id M, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

theorem IsDiffeomorphicRel.symm {N : SignedSubmanifold ε d V}
    (h : IsDiffeomorphicRel F M N) : IsDiffeomorphicRel F N M :=
  let ⟨f, g, hf, hg, hgf, hfg, hfF, hgF⟩ := h
  ⟨g, f, hg, hf, hfg, hgf, hgF, hfF⟩

theorem IsDiffeomorphicRel.mono {N : SignedSubmanifold ε d V} (h : IsDiffeomorphicRel F M N)
    (hF : F' ⊆ F) : IsDiffeomorphicRel F' M N :=
  let ⟨f, g, hf, hg, hgf, hfg, hfF, hgF⟩ := h
  ⟨f, g, hf, hg, hgf, hfg, hfF.mono (inter_subset_inter_right _ hF),
    hgF.mono (inter_subset_inter_right _ hF)⟩

theorem IsDiffeomorphicRel.trans {N : SignedSubmanifold ε d V}
    (h : IsDiffeomorphicRel F M N) (h' : IsDiffeomorphicRel F N L) :
    IsDiffeomorphicRel F M L := by
  obtain ⟨f, g, hf, hg, hgf, hfg, hfF, hgF⟩ := h
  obtain ⟨f', g', hf', hg', hgf', hfg', hfF', hgF'⟩ := h'
  refine ⟨f' ∘ f, g ∘ g', hf'.comp hf, hg.comp hg', fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · simp [hgf' (hf.1 hp), hgf hp]
  · simp [hfg (hg'.1 hp), hfg' hp]
  · have h1 : f p = p := hfF hp
    have h2 : p ∈ N.carrier ∩ F := ⟨h1 ▸ hf.1 hp.1, hp.2⟩
    simpa [h1] using hfF' h2
  · have h1 : g' p = p := hgF' hp
    have h2 : p ∈ N.carrier ∩ F := ⟨h1 ▸ hg'.1 hp.1, hp.2⟩
    simpa [h1] using hgF h2

/-- A signed submanifold is diffeomorphic to its image under a retractable map, relative to any
set of points which the map and its left inverse fix. -/
theorem isDiffeomorphicRel_map (G : Retractable V V) (hM : M.carrier ⊆ G.source)
    (hF : ∀ p ∈ F, G.toFun p = p ∧ G.invFun p = p) :
    IsDiffeomorphicRel F M (M.map G hM) := by
  refine ⟨G.toFun, G.invFun, isSignedMap_map G hM, isSignedMap_map_inv G hM,
    fun p hp => G.left_inv p (hM hp), ?_, fun p hp => (hF p hp.2).1, fun p hp => (hF p hp.2).2⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [G.left_inv x (hM hx)]

end Canon.SignedSubmanifold
