import Canon.Lemmas.Links2.SingularHomology.TransverseSimplices
import Canon.Published2.SingularHomology.AffineSimplex.Sanity
import Canon.Published2.SingularHomology.CrossProduct.Sanity
import Canon.Published2.SingularHomology.IntersectionNumber
import Canon.Published2.SingularHomology.LocalDegree.Sanity

/-!
# Tests for the intersection number of chains

* Two affine simplices which cross in interior points have the intersection number `1` or `-1`, the
  sign of the determinant of their edge vectors.
* The number is additive in both chains, and zero for disjoint chains.
* The intersection number of a boundary `∂b` and a chain whose boundary misses `b` is zero.
* The intersection number of an `n`-chain of `ℝⁿ` with a point is the local degree of the chain
  there.
-/

noncomputable section

namespace Published2.SingularHomology.IntersectionNumberSanity

open CategoryTheory Opposite Simplicial AlgebraicTopology Finset

section Crossing

variable {p q : ℕ} {v : Fin (p + 1) → EuclideanSpace ℝ (Fin (p + q))}
  {w : Fin (q + 1) → EuclideanSpace ℝ (Fin (p + q))}

/-- The local degree of a chain is the same at all points of a connected set which its boundary
misses. -/
theorem localDegree_eq_of_isPreconnected {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsPreconnected O)
    {z : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin n)))).X n}
    (hz : ∀ a ∈ O, z ∈ relativeCycles ℤ {a}ᶜ n) {a b : EuclideanSpace ℝ (Fin n)} (ha : a ∈ O)
    (hb : b ∈ O) : localDegree a ⟨z, hz a ha⟩ = localDegree b ⟨z, hz b hb⟩ := by
  have := Subtype.preconnectedSpace hO
  have h : IsLocallyConstant fun c : O => localDegree c.1 ⟨z, hz c.1 c.2⟩ := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun c => ?_
    have h1 := (continuous_subtype_val (p := (· ∈ O))).tendsto c |>.eventually
      (LocalDegreeSanity.eventually_localDegree_eq ⟨z, hz c.1 c.2⟩)
    exact h1.mono fun d ⟨_, hd⟩ => hd
  exact h.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

/-- Chains which differ by a chain that misses the point have the same degree there. -/
theorem localDegree_eq_of_sub_mem {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    {z z' : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin n)))).X n}
    (hz : z ∈ relativeCycles ℤ {a}ᶜ n) (hz' : z' ∈ relativeCycles ℤ {a}ᶜ n)
    (h : z - z' ∈ subspaceChains ℤ {a}ᶜ n) : localDegree a ⟨z, hz⟩ = localDegree a ⟨z', hz'⟩ := by
  rw [← sub_eq_zero, ← map_sub]
  exact LocalDegreeSanity.localDegree_eq_zero_of_mem _ h

/-- The local degree of the difference chain of two affine simplices at the difference of two
interior points. -/
theorem localDegree_differenceChain (h : (crossingMatrix v w).det ≠ 0)
    {x : stdSimplex ℝ (Fin (p + 1))} {y : stdSimplex ℝ (Fin (q + 1))} (hx : ∀ i, 0 < x i)
    (hy : ∀ k, 0 < y k) :
    localDegree (SingularSimplex.affine v x - SingularSimplex.affine w y)
        ⟨_, differenceChain_mem_of_pos h hx hy⟩ =
      (-1) ^ q * SignType.sign (crossingMatrix v w).det := by
  -- the barycentre of the simplex of the first shuffle
  let b : stdSimplex ℝ (Fin (p + q + 1)) := stdSimplex.barycenter
  have hb : ∀ t, 0 < b t := fun t => inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  obtain ⟨hx', hy'⟩ := map_firstShuffle_pos (p := p) (q := q) hb
  refine (localDegree_eq_of_isPreconnected (isPreconnected_difference v w) ?_
    ⟨x, y, hx, hy, rfl⟩ ⟨_, _, hx', hy', rfl⟩).trans ?_
  · rintro _ ⟨x', y', hx', hy', rfl⟩
    exact differenceChain_mem_of_pos h hx' hy'
  let u : Fin (p + q + 1) → EuclideanSpace ℝ (Fin (p + q)) := fun j =>
    v ((firstShuffle p q).1 j).1 - w ((firstShuffle p q).1 j).2
  have hu (s : Shuffle p q) (z : stdSimplex ℝ (Fin (p + q + 1))) :
      SingularSimplex.affine (fun j => v (s.1 j).1 - w (s.1 j).2) z =
        SingularSimplex.affine v (stdSimplex.map (Prod.fst ∘ s.1) z) -
          SingularSimplex.affine w (stdSimplex.map (Prod.snd ∘ s.1) z) := by
    rw [SingularSimplex.affine_map, SingularSimplex.affine_map]
    simp only [SingularSimplex.affine_apply, smul_sub, sum_sub_distrib, Function.comp_apply]
  have hdet : (LocalDegreeSanity.edgeMatrix u).det = (-1) ^ q * (crossingMatrix v w).det :=
    det_firstShuffle fun _ => rfl
  obtain ⟨h1, h2⟩ := LocalDegreeSanity.localDegree_affineSimplex u b hb
    (hdet ▸ mul_ne_zero (pow_ne_zero _ (by norm_num)) h)
  have key : ∀ (a : EuclideanSpace ℝ (Fin (p + q))) (_ : a = ∑ k, b k • u k)
      (hz : differenceChain (Finsupp.single (affineSimplex v) (1 : ℤ))
        (Finsupp.single (affineSimplex w) (1 : ℤ)) ∈ relativeCycles ℤ {a}ᶜ (p + q)),
      localDegree a ⟨_, hz⟩ = SignType.sign (LocalDegreeSanity.edgeMatrix u).det := by
    rintro _ rfl hz
    rw [← h2]
    refine localDegree_eq_of_sub_mem hz h1 ?_
    classical
    rw [differenceChain_affineSimplex, ← add_sum_erase _ _ (mem_univ (firstShuffle p q)),
      sign_firstShuffle]
    refine (congrArg (· ∈ subspaceChains ℤ _ _) (add_sub_cancel_left _ _)).mpr ?_
    refine Submodule.sum_mem _ fun s hs => (mem_singularChainsIn_iff _).2 fun ρ hρ z hz => ?_
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hρ)
    obtain ⟨h3, h4⟩ := eq_and_eq_of_affine_sub_eq h
      ((hu s z).symm.trans (Eq.trans hz (hu (firstShuffle p q) b)))
    exact (mem_erase.1 hs).1 (eq_firstShuffle_of_map_eq hb h3 h4)
  refine (key _ (hu _ b).symm _).trans ?_
  rw [hdet, sign_mul]
  rcases q.even_or_odd with hq | hq
  · rw [hq.neg_one_pow, hq.neg_one_pow, sign_one, one_mul, one_mul]
  · rw [hq.neg_one_pow, hq.neg_one_pow, Left.sign_neg, sign_one, neg_one_mul, neg_one_mul]
    exact SignType.coe_neg _

/-- **Affine simplices which cross.** If an affine `p`-simplex and an affine `q`-simplex of `ℝᵖ⁺ᑫ`
with linearly independent edge vectors have a common interior point, their intersection number is
the sign of the determinant of the edge vectors. -/
theorem intersectionNumber_affineSimplex (v : Fin (p + 1) → EuclideanSpace ℝ (Fin (p + q)))
    (w : Fin (q + 1) → EuclideanSpace ℝ (Fin (p + q))) (x : stdSimplex ℝ (Fin (p + 1)))
    (y : stdSimplex ℝ (Fin (q + 1))) (hx : ∀ i, 0 < x i) (hy : ∀ k, 0 < y k)
    (hxy : ∑ i, x i • v i = ∑ k, y k • w k)
    (h : (Matrix.of fun i j => (Fin.append (fun k => v k.succ - v 0) (fun k => w k.succ - w 0) j :
      EuclideanSpace ℝ (Fin (p + q))) i).det ≠ 0) :
    intersectionNumber (Finsupp.single (affineSimplex v) (1 : ℤ))
      (Finsupp.single (affineSimplex w) (1 : ℤ)) =
      SignType.sign (Matrix.of fun i j => (Fin.append (fun k => v k.succ - v 0)
        (fun k => w k.succ - w 0) j : EuclideanSpace ℝ (Fin (p + q))) i).det := by
  have h0 : SingularSimplex.affine v x - SingularSimplex.affine w y = 0 := sub_eq_zero.2 hxy
  have h1 := localDegree_differenceChain h hx hy
  have key : ∀ (a : EuclideanSpace ℝ (Fin (p + q))) (_ : a = 0)
      (hz : differenceChain (Finsupp.single (affineSimplex v) (1 : ℤ))
        (Finsupp.single (affineSimplex w) (1 : ℤ)) ∈ relativeCycles ℤ {a}ᶜ (p + q)),
      intersectionNumber (Finsupp.single (affineSimplex v) (1 : ℤ))
        (Finsupp.single (affineSimplex w) (1 : ℤ)) = (-1) ^ q * localDegree a ⟨_, hz⟩ := by
    rintro _ rfl hz
    exact dif_pos hz
  rw [key _ h0 (differenceChain_mem_of_pos h hx hy), h1, ← mul_assoc, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul]
  rfl

end Crossing

section Chains

variable {p q : ℕ} {A A' B B' : Set (EuclideanSpace ℝ (Fin (p + q)))}

/-- The intersection number is a local degree as soon as neither chain meets the boundary of the
other. -/
theorem intersectionNumber_eq
    {c : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).X p}
    {d : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).X q}
    (hc : c ∈ subspaceChains ℤ A p) (hc' : c ∈ relativeCycles ℤ A' p)
    (hd : d ∈ subspaceChains ℤ B q) (hd' : d ∈ relativeCycles ℤ B' q) (h1 : Disjoint A' B)
    (h2 : Disjoint A B') :
    ∃ h : differenceChain c d ∈ relativeCycles ℤ {0}ᶜ (p + q),
      intersectionNumber c d = (-1) ^ q * localDegree 0 ⟨_, h⟩ := by
  have h := differenceChain_mem_relativeCycles (a := 0) hc hc' hd hd'
    (fun x hx y hy he => Set.disjoint_left.1 h1 hx (sub_eq_zero.1 he ▸ hy))
    (fun x hx y hy he => Set.disjoint_left.1 h2 hx (sub_eq_zero.1 he ▸ hy))
  exact ⟨h, dif_pos h⟩

/-- The number is additive in the second chain. -/
theorem intersectionNumber_add_right
    {c : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).X p}
    {d d' : ((TopCat.singularChainComplexOver ℤ).obj
      (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).X q}
    (hc : c ∈ subspaceChains ℤ A p) (hc' : c ∈ relativeCycles ℤ A' p)
    (hd : d ∈ subspaceChains ℤ B q ⊓ relativeCycles ℤ B' q)
    (hd' : d' ∈ subspaceChains ℤ B q ⊓ relativeCycles ℤ B' q) (h1 : Disjoint A' B)
    (h2 : Disjoint A B') :
    intersectionNumber c (d + d') = intersectionNumber c d + intersectionNumber c d' := by
  obtain ⟨e, h⟩ := intersectionNumber_eq hc hc' hd.1 hd.2 h1 h2
  obtain ⟨e', h'⟩ := intersectionNumber_eq hc hc' hd'.1 hd'.2 h1 h2
  obtain ⟨e'', h''⟩ := intersectionNumber_eq hc hc' (add_mem hd.1 hd'.1) (add_mem hd.2 hd'.2) h1 h2
  rw [h, h', h'', ← mul_add, ← map_add]
  refine congrArg (fun z => (-1) ^ q * localDegree 0 z) (Subtype.ext ?_)
  exact (congrArg (push ℤ _ (p + q)) (map_add (crossProduct ℤ p q c) d d')).trans
    (map_add (push ℤ _ (p + q)) _ _)

/-- The number is additive in the first chain. -/
theorem intersectionNumber_add_left
    {c c' : ((TopCat.singularChainComplexOver ℤ).obj
      (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).X p}
    {d : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).X q}
    (hc : c ∈ subspaceChains ℤ A p ⊓ relativeCycles ℤ A' p)
    (hc' : c' ∈ subspaceChains ℤ A p ⊓ relativeCycles ℤ A' p) (hd : d ∈ subspaceChains ℤ B q)
    (hd' : d ∈ relativeCycles ℤ B' q) (h1 : Disjoint A' B) (h2 : Disjoint A B') :
    intersectionNumber (c + c') d = intersectionNumber c d + intersectionNumber c' d := by
  obtain ⟨e, h⟩ := intersectionNumber_eq hc.1 hc.2 hd hd' h1 h2
  obtain ⟨e', h'⟩ := intersectionNumber_eq hc'.1 hc'.2 hd hd' h1 h2
  obtain ⟨e'', h''⟩ := intersectionNumber_eq (add_mem hc.1 hc'.1) (add_mem hc.2 hc'.2) hd hd' h1 h2
  rw [h, h', h'', ← mul_add, ← map_add]
  refine congrArg (fun z => (-1) ^ q * localDegree 0 z) (Subtype.ext ?_)
  exact (congrArg (push ℤ _ (p + q))
    (LinearMap.congr_fun (map_add (crossProduct ℤ p q) c c') d)).trans
      (map_add (push ℤ _ (p + q)) _ _)

/-- Disjoint chains have the intersection number zero. -/
theorem intersectionNumber_eq_zero
    {c : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).X p}
    {d : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).X q}
    (hc : c ∈ subspaceChains ℤ A p) (hd : d ∈ subspaceChains ℤ B q) (h : Disjoint A B) :
    intersectionNumber c d = 0 := by
  obtain ⟨e, he⟩ := intersectionNumber_eq hc
    (RelativeCyclesSanity.relativeBoundaries_le_relativeCycles (Submodule.mem_sup_right hc)) hd
    (RelativeCyclesSanity.relativeBoundaries_le_relativeCycles (Submodule.mem_sup_right hd)) h h
  rw [he, LocalDegreeSanity.localDegree_eq_zero_of_mem, mul_zero]
  refine push_mem (ContinuousMap.fst - ContinuousMap.snd) (fun x hx he => ?_)
    (crossTo_mem rfl hc hd)
  exact Set.disjoint_left.1 h hx.1 ((sub_eq_zero.1 he : x.1 = x.2) ▸ hx.2)

/-- The intersection number of a boundary `∂b` and a chain whose boundary misses `b` is zero. -/
theorem intersectionNumber_boundary
    {b : ((TopCat.singularChainComplexOver ℤ).obj
      (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).X (p + 1)}
    {d : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).X q}
    (hb : b ∈ subspaceChains ℤ A (p + 1)) (hd : d ∈ relativeCycles ℤ B q) (h : Disjoint A B) :
    intersectionNumber ((((TopCat.singularChainComplexOver ℤ).obj
      (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).d (p + 1) p).hom b) d = 0 := by
  have h0 : (((TopCat.singularChainComplexOver ℤ).obj
      (TopCat.of (EuclideanSpace ℝ (Fin (p + q))))).d (p + 1) p).hom b ∈
        relativeCycles ℤ (∅ : Set (EuclideanSpace ℝ (Fin (p + q)))) p :=
    RelativeCyclesSanity.relativeBoundaries_le_relativeCycles (Submodule.mem_sup_left ⟨b, rfl⟩)
  obtain ⟨e, he⟩ := intersectionNumber_eq (RelativeCyclesSanity.d_mem_subspaceChains hb) h0
    ((RelativeCyclesSanity.mem_subspaceChains_iff d).2 fun _ _ _ => Set.mem_univ _) hd
    (Set.empty_disjoint _) h
  rw [he, (LocalDegreeSanity.localDegree_eq_zero_iff _).2, mul_zero]
  let D : C(EuclideanSpace ℝ (Fin (p + q)) × EuclideanSpace ℝ (Fin (p + q)), _) :=
    ContinuousMap.fst - ContinuousMap.snd
  rcases q with _ | q
  · have h1 := bd_crossTo_zero_right ℤ (show p + 1 + 0 = p + 0 + 1 by omega) b d
    exact Submodule.mem_sup_left ⟨_, (bd_push ℤ D _ _).trans (congrArg _ h1)⟩
  · have h1 := bd_crossTo ℤ (show p + 1 + (q + 1) = p + (q + 1) + 1 by omega) b d
    have h2 : push ℤ D _ (crossTo ℤ _ _ rfl (bd ℤ _ p b) d) =
        bd ℤ _ _ (push ℤ D _ (crossTo ℤ _ _ (by omega) b d)) -
          (-1 : ℤ) ^ (p + 1) • push ℤ D _ (crossTo ℤ _ _ (by omega) b (bd ℤ _ q d)) := by
      rw [bd_push, h1, map_add, map_smul, add_sub_cancel_right]
    refine (congrArg (· ∈ relativeBoundaries ℤ _ _) h2).mpr ?_
    refine Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ?_)
    refine Submodule.smul_mem _ _
      (push_mem (A := A ×ˢ B) (B := {0}ᶜ) D (fun x hx he => ?_) (crossTo_mem _ hb hd))
    exact Set.disjoint_left.1 h hx.1 ((sub_eq_zero.1 he : x.1 = x.2) ▸ hx.2)

end Chains

section Point

variable {n : ℕ} (a : EuclideanSpace ℝ (Fin n))

/-- The translation that takes `a` to the origin. -/
def translation : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
  ⟨fun x => x - a, continuous_id.sub continuous_const⟩

/-- The difference of a chain and a point is the translated chain. -/
theorem differenceChain_point (c : singularChain (EuclideanSpace ℝ (Fin n)) n) :
    differenceChain (q := 0) c (Finsupp.single (affineSimplex ![a]) (1 : ℤ)) =
      push ℤ (translation a) n c := by
  let D : C(EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), _) :=
    ContinuousMap.fst - ContinuousMap.snd
  change push ℤ D n (crossTo ℤ _ _ rfl c (Finsupp.single (affineSimplex ![a]) (1 : ℤ))) = _
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | single σ r =>
    obtain ⟨ρ, h1, h2⟩ := CrossProductSanity.crossProduct_point ℤ σ (affineSimplex ![a])
    have h3 : (TopCat.toSSet.map (TopCat.ofHom D)).app (op ⦋n⦌) ρ =
        (TopCat.toSSet.map (TopCat.ofHom (translation a))).app (op ⦋n⦌) σ := by
      refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun z => ?_)
      have h4 := congrArg D (h2 z)
      refine h4.trans (congrArg (TopCat.toSSetObjEquiv _ _ σ z - ·) ?_)
      exact AffineSimplexSanity.affineSimplex_vertex ![a] 0
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, LinearMap.smul_apply, map_smul,
      map_smul]
    refine congrArg (r • ·) ((congrArg (push ℤ D n) h1).trans ?_)
    rw [push, push, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, h3]

/-- The intersection number of an `n`-chain of `ℝⁿ` with a point is the local degree of the chain at
the point. -/
theorem intersectionNumber_point (z : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n) :
    intersectionNumber (q := 0) z.1 (Finsupp.single (affineSimplex ![a]) (1 : ℤ)) =
      localDegree a z := by
  have h0 : Set.MapsTo (translation a) {a}ᶜ {0}ᶜ := fun x hx h => hx (sub_eq_zero.1 h)
  have h1 : push ℤ (translation a) n (simplexAround a) = simplexAround 0 := by
    rw [simplexAround, push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    refine congrArg (Finsupp.single · 1) ((TopCat.toSSetObjEquiv _ _).injective
      (ContinuousMap.ext fun z => ?_))
    change a + _ - a = 0 + _
    rw [add_sub_cancel_left, zero_add]
  have h2 : push ℤ (translation a) n z.1 ∈ relativeCycles ℤ {0}ᶜ n := by
    rcases n with _ | n
    · exact mem_relativeCycles_int.2 (Submodule.zero_mem _)
    · exact (congrArg (· ∈ singularChainsIn _ _ n) (bd_push ℤ (translation a) n z.1)).mpr
        (push_mem _ h0 z.2)
  have h3 : localDegree 0 ⟨_, h2⟩ = localDegree a z := by
    obtain ⟨_, ⟨b, rfl⟩, u, hu, h⟩ :=
      Submodule.mem_sup.1 (localDegree_eq_iff.1 (Eq.refl (localDegree a z)))
    let T := (((TopCat.singularChainComplexOver ℤ).map (TopCat.ofHom (translation a))).f n).hom
    have h4 := congrArg T h
    rw [map_add, map_sub, map_smul, show T (simplexAround a) = simplexAround 0 from h1] at h4
    refine localDegree_eq_iff.2 (h4 ▸ Submodule.add_mem_sup ⟨_, bd_push ℤ _ n b⟩ (push_mem _ h0 hu))
  have h4 : differenceChain (q := 0) z.1 (Finsupp.single (affineSimplex ![a]) (1 : ℤ)) ∈
      relativeCycles ℤ {0}ᶜ n := (differenceChain_point a z.1).symm ▸ h2
  refine (dif_pos h4).trans ?_
  rw [pow_zero, one_mul, ← h3]
  exact congrArg (localDegree 0) (Subtype.ext (differenceChain_point a z.1))

end Point

end Published2.SingularHomology.IntersectionNumberSanity

end
