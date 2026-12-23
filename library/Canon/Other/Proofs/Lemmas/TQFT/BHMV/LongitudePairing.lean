import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairStacks

/-!
# Longitudes under the meridians keep the empty pairing

Let a polynomial threaded along the core and a meridian of the solid torus be `c` times the empty
link. Inserting below the product of its values at the meridian operators of some holes the one of
its values at their longitude operators multiplies the empty pairing by `c` for each hole.

## Main results

* `Canon.BHMVPlanar.emptyPairing_prod_meridians_longitudes`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (LoopShape)

variable {genera : List ℕ} {R : Type*} [CommRing R] {A : Rˣ}
  {T U : (q : (k : Fin genera.length) × Fin genera[k]) →
    Module.End R (bhmvStateSpace R A genera)}
  {P : Polynomial R} {c : R} {l : List ((k : Fin genera.length) × Fin genera[k])}
  {q : (k : Fin genera.length) × Fin genera[k]}

/-- A polynomial in a meridian and in a longitude of one hole adds stacks to a link, whose unions
with a link equal to it near the hole have, combined alike, the value of the core and a meridian. -/
lemma exists_pair_expansion (hT : (meridianKind q.1 q.2).Adds (T q))
    (hU : (longitudeKind q.1 q.2).Adds (U q))
    (hP : SkeinModule.threadEach SolidTorus.orientation A (SolidTorus.coreMeridian 1 one_pos)
      (fun _ => P) = c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _))
    (K : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    ∃ L : Fin (P.natDegree + 1) → Fin (P.natDegree + 1) →
        FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      Polynomial.aeval (T q) P (Polynomial.aeval (U q) P (bhmvStateSpace.vector R A K)) =
        ∑ a : Fin (P.natDegree + 1), ∑ b : Fin (P.natDegree + 1),
          (P.coeff a * P.coeff b) • bhmvStateSpace.vector R A (L a b) ∧
      ∀ (B : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
        (K' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        K'.support = B ∪ (inSpace K).support →
        (∀ x ∈ K'.image, x ∈ nearHole q.1 q.2 → x ∈ (inSpace K).image) →
        ∀ L' : Fin (P.natDegree + 1) → Fin (P.natDegree + 1) →
            FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
          (∀ a b, (L' a b).support = B ∪ (inSpace (L a b)).support) →
          ∑ a : Fin (P.natDegree + 1), ∑ b : Fin (P.natDegree + 1),
              (P.coeff a * P.coeff b) • SkeinModule.mk (standardOrientation 3) R A (L' a b) =
            c • SkeinModule.mk (standardOrientation 3) R A K' := by
  obtain ⟨S, V, hS, hSS, hV, hVV, hSV, hval⟩ := exists_pairStacks q.1 q.2 A
    (FramedLink.isCompact_image (inSpace K)) (image_inSpace_subset K) (P.natDegree + 1) (R := R)
  choose Lb hLb hTb using fun b : Fin (P.natDegree + 1) => hU.exists_apply_pow b (V b) K
    (fun i => (hV b i).1) (fun i => (hV b i).2) fun i i' h => by
      simpa [longitudeKind] using hVV b i i' h
  have hLbi : ∀ b, (inSpace (Lb b)).image ⊆ (inSpace K).image ∪ ⋃ i', (V b i').curve := fun b => by
    rw [FramedLink.image, hLb, image_union, image_iUnion]
    refine union_subset (iUnion_subset fun i => ?_) subset_union_left
    rw [LoopKind.proj_support]
    exact ((image_id _).subset.trans (subset_iUnion (fun i' => (V b i').curve) i)).trans
      subset_union_right
  choose L hL hTL using fun a b : Fin (P.natDegree + 1) => hT.exists_apply_pow a
    (fun i : Fin a => S i) (Lb b) (fun i => hS i (by omega))
    (fun i => (meridianKind q.1 q.2).avoids_mono (hLbi b) (hSV i b))
    fun i i' h => hSS i i' h
  refine ⟨L, ?_, fun B K' hK' hnear L' hL' => hval P c (Nat.lt_succ_self _) hP K' hnear L'
    fun a b => ?_⟩
  · simp only [Polynomial.aeval_eq_sum_range' (n := P.natDegree + 1) (Nat.lt_succ_self _),
      Finset.sum_range, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hTb,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [← hTL a b, mul_comm]
  · rw [hL', hL, hLb, hK']
    ext x
    simp only [mem_union]
    tauto

/-- A polynomial in a meridian and in a longitude of one hole, below those in the meridians of
other holes, multiplies the empty pairing of a link by the value of the core and a meridian. -/
lemma emptyPairing_prod_pair_vector (hT : ∀ q, (meridianKind q.1 q.2).Adds (T q))
    (hU : ∀ q, (longitudeKind q.1 q.2).Adds (U q))
    (hP : SkeinModule.threadEach SolidTorus.orientation A (SolidTorus.coreMeridian 1 one_pos)
      (fun _ => P) = c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _))
    (hq : q ∉ l) (K : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    emptyPairing R A genera ((l.map fun q => Polynomial.aeval (T q) P).prod
        (Polynomial.aeval (T q) P (Polynomial.aeval (U q) P (bhmvStateSpace.vector R A K)))) =
      c • emptyPairing R A genera ((l.map fun q => Polynomial.aeval (T q) P).prod
        (bhmvStateSpace.vector R A K)) := by
  obtain ⟨Lab, hexpand, hval⟩ := exists_pair_expansion (hT q) (hU q) hP K
  set D := (inSpace K).image ∪ ⋃ a, ⋃ b, (inSpace (Lab a b)).image
  obtain ⟨ι, _, w, B, hB, hexp⟩ := exists_expansion hT P l (D := D)
    ((FramedLink.isCompact_image _).union (isCompact_iUnion fun a => isCompact_iUnion fun b =>
      FramedLink.isCompact_image _))
    (union_subset (image_inSpace_subset K) (iUnion_subset fun a => iUnion_subset fun b =>
      image_inSpace_subset _))
  obtain ⟨LK, hLK, hTK⟩ := hexp K subset_union_left
  choose LL hLL hTLL using fun a b => hexp (Lab a b) (subset_union_of_subset_right
    (subset_iUnion_of_subset a (subset_iUnion (fun b => (inSpace (Lab a b)).image) b)) _)
  have hkey : ∀ e, ∑ a : Fin (P.natDegree + 1), ∑ b : Fin (P.natDegree + 1),
      (P.coeff a * P.coeff b) • SkeinModule.mk (standardOrientation 3) R A (inSpace (LL a b e)) =
        c • SkeinModule.mk (standardOrientation 3) R A (inSpace (LK e)) := fun e => by
    refine hval (B e).support (inSpace (LK e)) (hLK e) (fun x hx hn => ?_)
      (fun a b => inSpace (LL a b e)) fun a b => hLL a b e
    rw [FramedLink.image, hLK, image_union] at hx
    rcases hx with hx | hx
    · obtain ⟨q', hq', hxq⟩ := (hB e).2.2 x hx
      exact absurd hn (notMem_nearHole_of_mem_cutPlane (fun h => hq (by rwa [h] at hq')) hxq)
    · exact hx
  rw [hexpand, hTK]
  simp only [map_sum, map_smul, hTLL, emptyPairing_vector, Finset.smul_sum]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_comm c, ← hkey e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _

/-- A polynomial in a meridian and in a longitude of one hole, below those in the meridians of
other holes, multiplies the empty pairing by the value of the core and a meridian. -/
theorem emptyPairing_prod_pair (hT : ∀ q, (meridianKind q.1 q.2).Adds (T q))
    (hU : ∀ q, (longitudeKind q.1 q.2).Adds (U q))
    (hP : SkeinModule.threadEach SolidTorus.orientation A (SolidTorus.coreMeridian 1 one_pos)
      (fun _ => P) = c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _))
    (hq : q ∉ l) (v : bhmvStateSpace R A genera) :
    emptyPairing R A genera ((l.map fun q => Polynomial.aeval (T q) P).prod
        (Polynomial.aeval (T q) P (Polynomial.aeval (U q) P v))) =
      c • emptyPairing R A genera ((l.map fun q => Polynomial.aeval (T q) P).prod v) :=
  LinearMap.congr_fun (f := (emptyPairing R A genera).comp
    ((l.map fun q => Polynomial.aeval (T q) P).prod.comp
      ((Polynomial.aeval (T q) P).comp (Polynomial.aeval (U q) P))))
    (g := c • (emptyPairing R A genera).comp (l.map fun q => Polynomial.aeval (T q) P).prod)
    (Submodule.linearMap_qext _ (SkeinModule.hom_ext fun K =>
      emptyPairing_prod_pair_vector hT hU hP hq K)) v

/-- The values of a polynomial at the meridian operators of distinct holes above those at their
longitude operators multiply the empty pairing by a power of the value of the core and a
meridian. -/
theorem emptyPairing_prod_meridians_longitudes (hT : ∀ q, (meridianKind q.1 q.2).Adds (T q))
    (hU : ∀ q, (longitudeKind q.1 q.2).Adds (U q))
    (hP : SkeinModule.threadEach SolidTorus.orientation A (SolidTorus.coreMeridian 1 one_pos)
      (fun _ => P) = c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _))
    (hl : l.Nodup)
    (v : bhmvStateSpace R A genera) :
    emptyPairing R A genera ((l.map fun q => Polynomial.aeval (T q) P).prod
        ((l.reverse.map fun q => Polynomial.aeval (U q) P).prod v)) =
      c ^ l.length • emptyPairing R A genera v := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l q ih =>
    obtain ⟨hl', -, hd⟩ := List.nodup_append.1 hl
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Module.End.mul_apply]
    rw [emptyPairing_prod_pair hT hU hP
      (fun h => hd q h q List.mem_cons_self rfl) _, ih hl', smul_smul, List.length_append,
      List.length_singleton, pow_succ']

end Canon.BHMVPlanar
