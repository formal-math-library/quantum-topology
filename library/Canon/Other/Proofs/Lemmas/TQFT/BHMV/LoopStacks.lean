import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutLoops

/-!
# Stacks of loops near the boundary

A power of the operator which adds a loop of a kind adds a stack of such loops, each avoiding
those before it. Nested meridians are such a stack, so a product of polynomials in the operators
adding meridians sends the vectors of all links in a compact part to combinations with the same
coefficients of the unions with finitely many links in the cuts.

## Main results

* `Canon.BHMVPlanar.LoopKind.Adds.exists_apply_pow`
* `Canon.BHMVPlanar.exists_expansion`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (LoopShape)

variable {genera : List ℕ} {R : Type*} [CommRing R] {A : Rˣ}

namespace LoopKind

variable {κ : LoopKind genera}

/-- A power of an operator which adds a loop adds a stack of loops. -/
theorem Adds.exists_apply_pow {T : Module.End R (bhmvStateSpace R A genera)} (h : κ.Adds T) :
    ∀ (n : ℕ) (S : Fin n → LoopShape) (K : FramedLink (𝓡 3) (standardHandlebodyUnion genera)),
      (∀ i, κ.Allowed (S i)) → (∀ i, κ.Avoids (S i) (inSpace K).image) →
      (∀ i j, j < i → κ.Avoids (S i) (κ.toFun '' (S j).curve)) →
        ∃ L : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
          (inSpace L).support = (⋃ i, κ.support (S i)) ∪ (inSpace K).support ∧
            (T ^ n) (bhmvStateSpace.vector R A K) = bhmvStateSpace.vector R A L := by
  intro n
  induction n with
  | zero => exact fun S K _ _ _ => ⟨K, by simp, rfl⟩
  | succ n ih =>
    intro S K hS hK hne
    obtain ⟨L, hL, hTL⟩ := ih (fun i => S i.castSucc) K (fun i => hS _) (fun i => hK _)
      fun i j hij => hne _ _ (by simpa using hij)
    have hav : κ.Avoids (S (Fin.last n)) (inSpace L).image := κ.avoids_of_forall fun x hx => by
      rw [FramedLink.image, hL, image_union, image_iUnion] at hx
      rcases hx with hx | hx
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        rw [proj_support] at hi
        exact κ.avoids_mono (singleton_subset_iff.2 hi) (hne _ _ (Fin.castSucc_lt_last i))
      · exact κ.avoids_mono (singleton_subset_iff.2 hx) (hK _)
    obtain ⟨L', hL', hTL'⟩ := h L (S (Fin.last n)) (hS _) hav
    refine ⟨L', ?_, by rw [pow_succ', Module.End.mul_apply, hTL, hTL']⟩
    rw [hL', hL, ← union_assoc]
    congr 1
    refine Subset.antisymm (union_subset (subset_iUnion (fun i => κ.support (S i)) _)
      (iUnion_subset fun i => subset_iUnion (fun i => κ.support (S i)) i.castSucc))
      (iUnion_subset fun i => ?_)
    induction i using Fin.lastCases with
    | last => exact subset_union_left
    | cast i => exact subset_union_of_subset_right (subset_iUnion
        (fun i : Fin n => κ.support (S i.castSucc)) i) _

end LoopKind

variable (k : Fin genera.length) (j : Fin genera[k])

/-- The half plane over the cut through a hole, within its handlebody. -/
def cutPlane : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 = holeX k j ∧ 1 < x 1 ∧ x 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1}

variable {k j}

/-- A shrunk cut shape is a cut shape. -/
lemma isCutShape_shrink {S : LoopShape} (hS : IsCutShape k j S) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : IsCutShape k j (S.shrink r hr) := by
  refine ⟨hS.height_eq, fun t ht => hS.inside (r * t) ⟨?_, ?_⟩⟩
  · nlinarith [ht.1, ht.2]
  · nlinarith [ht.1, ht.2]

/-- A shrunk shape still encloses what a small enough middle square of the shape does. -/
lemma encloses_shrink {S : LoopShape} {D : Set (EuclideanSpace ℝ (Fin 3))} {a r ε : ℝ} (hr : 0 < r)
    (har : a ≤ r * (7 / 10)) (hε : 0 ≤ ε)
    (h : ∀ x ∈ D, |x 0 - holeX k j| ≤ ε → 1 < x 1 → x 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 →
      x 1 ∈ Ioo (S.fst (-a)) (S.fst a) ∧ x 2 ∈ Ioo (S.snd (-a)) (S.snd a)) :
    Encloses k j (S.shrink r hr) D := by
  intro x hx e0 e1 e2
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h x hx (by rw [e0, sub_self, abs_zero]; exact hε) e1 e2
  exact ⟨⟨(S.strictMono_fst.monotone (by linarith)).trans_lt a1,
    a2.trans_le (S.strictMono_fst.monotone (by linarith))⟩,
    (S.strictMono_snd.monotone (by linarith)).trans_lt b1,
    b2.trans_le (S.strictMono_snd.monotone (by linarith))⟩

/-- A shrunk loop encloses a much smaller one. -/
lemma encloses_shrink_shrink {S : LoopShape} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (h : r' < r * (7 / 10)) :
    Encloses k j (S.shrink r hr) (turnAxes '' (S.shrink r' hr').curve) := by
  rintro _ ⟨q, ⟨a, b, hab, q0, q1, -⟩, rfl⟩ - - -
  have ha := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (show a * a ≤ 1 by nlinarith))
  have hb := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (show b * b ≤ 1 by nlinarith))
  have h1 : turnAxes q 1 = S.fst (r' * a) := by simpa [LoopShape.shrink] using q0
  have h2 : turnAxes q 2 = S.snd (r' * b) := by simpa [LoopShape.shrink] using q1
  rw [h1, h2]
  exact ⟨⟨S.strictMono_fst (by nlinarith), S.strictMono_fst (by nlinarith)⟩,
    S.strictMono_snd (by nlinarith), S.strictMono_snd (by nlinarith)⟩

/-- The `i`-th of nested copies of a shape, of `M` at most. -/
def nest (S : LoopShape) (M i : ℕ) : LoopShape :=
  S.shrink ((2 : ℝ) ^ i / 2 ^ M) (by positivity)

lemma isCutShape_nest {S : LoopShape} (hS : IsCutShape k j S) {M i : ℕ} (hi : i ≤ M) :
    IsCutShape k j (nest S M i) :=
  isCutShape_shrink hS _ ((div_le_one (by positivity)).2 (pow_le_pow_right₀ one_le_two hi))

lemma encloses_nest {S : LoopShape} {D : Set (EuclideanSpace ℝ (Fin 3))} {M i : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ∀ x ∈ D, |x 0 - holeX k j| ≤ ε → 1 < x 1 → x 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 →
      x 1 ∈ Ioo (S.fst (-(7 / 10 / 2 ^ M))) (S.fst (7 / 10 / 2 ^ M)) ∧
        x 2 ∈ Ioo (S.snd (-(7 / 10 / 2 ^ M))) (S.snd (7 / 10 / 2 ^ M))) :
    Encloses k j (nest S M i) D := by
  refine encloses_shrink _ ?_ hε h
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by norm_num) (one_le_pow₀ one_le_two))
    (by positivity)

lemma encloses_nest_nest (S : LoopShape) (M : ℕ) {i i' : ℕ} (h : i' < i) :
    Encloses k j (nest S M i) (turnAxes '' (nest S M i').curve) := by
  refine encloses_shrink_shrink _ _ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [div_mul_eq_mul_div]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
  have : (0 : ℝ) < 2 ^ i' := by positivity
  rw [pow_add, pow_add]
  nlinarith

lemma image_nest_subset_cutPlane {S : LoopShape} (hS : IsCutShape k j S) {M i : ℕ} (hi : i ≤ M) :
    turnAxes '' (nest S M i).curve ⊆ cutPlane k j := fun _ hp =>
  (mem_union_of_cut (isCutShape_nest hS hi) hp).2

variable {T : (q : (k : Fin genera.length) × Fin genera[k]) →
  Module.End R (bhmvStateSpace R A genera)}

/-- A product of polynomials in the operators adding meridians sends all vectors of links in a
compact part to combinations, with fixed coefficients, of their unions with links in the cuts. -/
theorem exists_expansion (hT : ∀ q, (meridianKind q.1 q.2).Adds (T q)) (P : Polynomial R)
    (l : List ((k : Fin genera.length) × Fin genera[k])) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsCompact D) (hDU : D ⊆ standardHandlebodyUnion genera) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → R)
      (B : ι → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      (∀ e, Disjoint (B e).image D ∧ (B e).image ⊆ standardHandlebodyUnion genera ∧
        ∀ x ∈ (B e).image, ∃ q ∈ l, x ∈ cutPlane q.1 q.2) ∧
      ∀ K : FramedLink (𝓡 3) (standardHandlebodyUnion genera), (inSpace K).image ⊆ D →
        ∃ L : ι → FramedLink (𝓡 3) (standardHandlebodyUnion genera),
          (∀ e, (inSpace (L e)).support = (B e).support ∪ (inSpace K).support) ∧
            (l.map fun q => Polynomial.aeval (T q) P).prod (bhmvStateSpace.vector R A K) =
              ∑ e, w e • bhmvStateSpace.vector R A (L e) := by
  induction l with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => FramedLink.emptyLink _ _,
      fun _ => ⟨?_, ?_, ?_⟩, fun K _ => ⟨fun _ => K, fun _ => ?_, ?_⟩⟩ <;>
      simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
  | cons q l ih =>
    obtain ⟨ι, hι, w, B, hB, hexp⟩ := ih
    set M := P.natDegree + 1
    set D' := D ∪ ⋃ e, (B e).image
    have hD' : IsCompact D' :=
      hD.union (isCompact_iUnion fun e => FramedLink.isCompact_image _)
    have hD'U : D' ⊆ standardHandlebodyUnion genera :=
      union_subset hDU (iUnion_subset fun e => (hB e).2.1)
    obtain ⟨S, ε, hS, hε, -, hin⟩ := exists_cutShape q.1 q.2 hD' hD'U
      (a := 7 / 10 / 2 ^ M) (by positivity)
      ((div_le_self (by norm_num) (one_le_pow₀ one_le_two)).trans_lt (by norm_num))
    let U : (n : Fin M) → Fin n → LoopShape := fun n i => nest S M i
    have hUallow : ∀ n i, IsCutShape q.1 q.2 (U n i) := fun n i =>
      isCutShape_nest hS (by omega)
    have hUD : ∀ n i, Encloses q.1 q.2 (U n i) D' := fun n i => encloses_nest hε.le hin
    have hsep : ∀ n, LoopShape.IsSeparated (U n) := fun n => by
      have key : ∀ {i i' : Fin n}, i' < i → Disjoint (U n i).curve (U n i').curve := fun {i i'} h =>
        (disjoint_image_iff turnAxes.injective).1 ((meridianKind q.1 q.2).disjoint (hUallow n i)
          (encloses_nest_nest S M h))
      intro i i' hne
      rcases lt_or_gt_of_ne hne with h | h
      exacts [(key h).symm, key h]
    let stack : Fin M → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun n =>
      (LoopShape.link (U n) (hsep n)).map (meridianKind q.1 q.2).contMDiff
        (meridianKind q.1 q.2).injective (meridianKind q.1 q.2).injective_mfderiv
    have hstack : ∀ n, (stack n).support = ⋃ i, (meridianKind q.1 q.2).support
        (U n i) := fun n => by
      rw [FramedLink.support_map, LoopShape.support_link, image_iUnion, image_iUnion]
      rfl
    have hstack' : ∀ n, (stack n).image = ⋃ i, turnAxes '' (U n i).curve := fun n => by
      rw [FramedLink.image, hstack, image_iUnion]
      exact iUnion_congr fun i => LoopKind.proj_support _ _
    have hdis : ∀ n, Disjoint (stack n).image D' := fun n => by
      rw [hstack', disjoint_iUnion_left]
      exact fun i => (meridianKind q.1 q.2).disjoint (hUallow n i) (hUD n i)
    have hd : ∀ n e, Disjoint (stack n).image (B e).image := fun n e =>
      (hdis n).mono_right ((subset_iUnion (fun e => (B e).image) e).trans subset_union_right)
    refine ⟨Fin M × ι, inferInstance, fun p => P.coeff p.1 * w p.2,
      fun p => (stack p.1).union (B p.2) (hd p.1 p.2), fun p => ⟨?_, ?_, ?_⟩, fun K hK => ?_⟩
    · rw [FramedLink.image_union, disjoint_union_left]
      exact ⟨(hdis p.1).mono_right subset_union_left, (hB p.2).1⟩
    · rw [FramedLink.image_union, hstack']
      exact union_subset
        (iUnion_subset fun i => (meridianKind q.1 q.2).image_subset (hUallow p.1 i)) (hB p.2).2.1
    · intro x hx
      rw [FramedLink.image_union, hstack'] at hx
      rcases hx with hx | hx
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact ⟨q, List.mem_cons_self, image_nest_subset_cutPlane hS (by omega) hi⟩
      · obtain ⟨q', hq', hx'⟩ := (hB p.2).2.2 x hx
        exact ⟨q', List.mem_cons_of_mem _ hq', hx'⟩
    obtain ⟨L, hL, hval⟩ := hexp K hK
    have hLD : ∀ e, (inSpace (L e)).image ⊆ D' := fun e => by
      rw [FramedLink.image, hL e, image_union]
      exact union_subset ((subset_iUnion (fun e => (B e).image) e).trans subset_union_right)
        (hK.trans subset_union_left)
    choose L' hL' hTL' using fun p : Fin M × ι => (hT q).exists_apply_pow p.1 (U p.1) (L p.2)
      (fun i => hUallow _ i)
      (fun i => (meridianKind q.1 q.2).avoids_mono (hLD p.2) (hUD p.1 i))
      fun i i' h => encloses_nest_nest S M h
    refine ⟨L', fun p => ?_, ?_⟩
    · rw [hL' p, hL p.2, FramedLink.support_union, hstack, union_assoc]
    · rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hval, map_sum,
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, Polynomial.aeval_eq_sum_range' (n := M) (Nat.lt_succ_self _),
        Finset.sum_range, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [LinearMap.smul_apply, hTL' (n, e), smul_smul, mul_comm (w e)]

end Canon.BHMVPlanar
