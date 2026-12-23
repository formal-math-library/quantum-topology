import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity
import Mathlib.Topology.Connected.Clopen

/-!
# The Euler characteristic of two pieces glued along a seam

A space made of two closed pieces, whose common part has a neighbourhood `Y × ℝ` cut at `0` by
the two pieces, has the sum of the Euler characteristics of the pieces less that of `Y`.

## Main results

* `HasEulerChar.of_seam`.
* `HasEulerChar.of_seam_clopen`.
-/

noncomputable section

open Set Function Topology
open scoped ContinuousMap unitInterval

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A set onto which a larger one shrinks, fixing it, is homotopy equivalent to it. -/
theorem exists_homotopyEquiv_of_shrink {A U : Set X} (hAU : A ⊆ U) (H : C(I × U, U))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x) : X) ∈ A)
    (hfix : ∀ x : U, (x : X) ∈ A → H (1, x) = x) : Nonempty (A ≃ₕ U) :=
  ⟨{ toFun := ContinuousMap.inclusion hAU
     invFun := ⟨fun x ↦ ⟨H (1, x), h1 x⟩, by fun_prop⟩
     left_inv := ⟨ContinuousMap.Homotopy.cast (.refl _) rfl
       (ContinuousMap.ext fun a ↦ Subtype.ext
         (congrArg (fun u : U ↦ (u : X)) (hfix ⟨a.1, hAU a.2⟩ a.2)))⟩
     right_inv := ⟨{
       toFun := fun p ↦ H (σ p.1, p.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun x ↦ by simp; rfl
       map_one_left := fun x ↦ by simp [h0] }⟩ }⟩

section Seam

variable {A B : Set X} {e : Y × ℝ → X}

/-- The seam added to the first piece gives an open set. -/
theorem isOpen_union_seam (hB : IsClosed B) (hcover : A ∪ B = univ) (he : IsOpenEmbedding e)
    (hAB : A ∩ B ⊆ range e) : IsOpen (A ∪ range e) := by
  have h : A ∪ range e = (B \ range e)ᶜ := Set.ext fun x ↦ by
    have hx : x ∈ A ∪ B := hcover ▸ mem_univ x
    have := @hAB x
    simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_sdiff] at this hx ⊢
    tauto
  rw [h]
  exact (hB.sdiff he.isOpen_range).isOpen_compl

/-- The first piece is homotopy equivalent to its union with the seam. -/
theorem nonempty_homotopyEquiv_seam (hB : IsClosed B) (he : IsOpenEmbedding e)
    (hAe : ∀ p, e p ∈ A ↔ p.2 ≤ 0) (hBe : ∀ p, e p ∈ B ↔ 0 ≤ p.2) (hAB : A ∩ B ⊆ range e) :
    Nonempty (A ≃ₕ ↥(A ∪ range e)) := by
  rcases isEmpty_or_nonempty (Y × ℝ) with hY | hY
  · rw [range_eq_empty, union_empty]
    exact ⟨.refl _⟩
  set U := A ∪ range e with hU
  set inv := invFun e with hinv
  have hinv' : ∀ p, inv (e p) = p := leftInverse_invFun he.injective
  have hcont : ContinuousOn inv (range e) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun x : range e ↦ inv x.1) := by
      rw [show (fun x : range e ↦ inv x.1) = he.isEmbedding.toHomeomorph.symm from funext ?_]
      · exact he.isEmbedding.toHomeomorph.symm.continuous
      · rintro ⟨_, p, rfl⟩
        exact (hinv' p).trans (he.isEmbedding.toHomeomorph_symm_apply p).symm
    exact h
  classical
  let g : I × U → X := fun q ↦ if (q.2 : X) ∈ range e then
    e ((inv q.2).1, min (inv q.2).2 ((1 - (q.1 : ℝ)) * (inv q.2).2)) else q.2
  have hg : ∀ s p (h : e p ∈ U), g (s, ⟨e p, h⟩) = e (p.1, min p.2 ((1 - (s : ℝ)) * p.2)) :=
    fun s p h ↦ by simp [g, hinv']
  have hnot : ∀ q : I × U, (q.2 : X) ∉ range e → g q = q.2 := fun q h ↦ if_neg h
  have hmin : ∀ (s : I) (t : ℝ), t ≤ 0 → min t ((1 - (s : ℝ)) * t) = t := fun s t ht ↦
    min_eq_left (by nlinarith [s.2.1, s.2.2])
  have hmem : ∀ q, g q ∈ U := fun q ↦ by
    by_cases h : (q.2 : X) ∈ range e
    · obtain ⟨p, hp⟩ := h
      refine Or.inr ?_
      obtain ⟨s, x, hx⟩ := q
      subst hp
      rw [hg]
      exact mem_range_self _
    · rw [hnot q h]
      exact q.2.2
  have hcg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun q ↦ ?_
    by_cases h : (q.2 : X) ∈ range e
    · have hO : IsOpen {q : I × U | (q.2 : X) ∈ range e} :=
        he.isOpen_range.preimage (by fun_prop)
      refine ContinuousOn.continuousAt (s := {q : I × U | (q.2 : X) ∈ range e}) ?_ (hO.mem_nhds h)
      refine ContinuousOn.congr (f := fun q : I × U ↦
        e ((inv q.2).1, min (inv q.2).2 ((1 - (q.1 : ℝ)) * (inv q.2).2))) ?_
        fun q' h' ↦ if_pos h'
      refine he.continuous.comp_continuousOn ?_
      have hi : ContinuousOn (fun q : I × U ↦ inv q.2) {q : I × U | (q.2 : X) ∈ range e} :=
        hcont.comp (by fun_prop) fun _ hq ↦ hq
      exact hi.fst.prodMk (hi.snd.inf ((by fun_prop : ContinuousOn _ _).mul hi.snd))
    · -- near such a point the map is the projection
      have hx : (q.2 : X) ∉ B := fun hB' ↦
        h (hAB ⟨q.2.2.resolve_right h, hB'⟩)
      refine ContinuousAt.congr (f := fun q : I × U ↦ (q.2 : X)) (by fun_prop) ?_
      refine Filter.eventuallyEq_of_mem (((hB.isOpen_compl.preimage
        (by fun_prop : Continuous fun q : I × U ↦ (q.2 : X)))).mem_nhds hx) fun q' hq' ↦ ?_
      obtain ⟨s, x, hxU⟩ := q'
      by_cases h' : x ∈ range e
      · obtain ⟨p, rfl⟩ := h'
        have hp : p.2 ≤ 0 := (lt_of_not_ge fun hp ↦ hq' ((hBe p).2 hp)).le
        rw [hg, hmin s p.2 hp]
      · exact (hnot (s, ⟨x, hxU⟩) h').symm
  refine exists_homotopyEquiv_of_shrink (subset_union_left) ⟨fun q ↦ ⟨g q, hmem q⟩,
    hcg.subtype_mk _⟩ (fun x ↦ Subtype.ext ?_) (fun x ↦ ?_) fun x hx ↦ Subtype.ext ?_
  · show g (0, x) = x
    obtain ⟨x, hxU⟩ := x
    by_cases h : x ∈ range e
    · obtain ⟨p, rfl⟩ := h
      simp [hg]
    · exact hnot _ h
  · show g (1, x) ∈ A
    obtain ⟨x, hxU⟩ := x
    by_cases h : x ∈ range e
    · obtain ⟨p, rfl⟩ := h
      rw [hg, hAe]
      simp
    · rw [hnot _ h]
      exact hxU.resolve_right h
  · show g (1, x) = x
    obtain ⟨x, hxU⟩ := x
    by_cases h : x ∈ range e
    · obtain ⟨p, rfl⟩ := h
      rw [hg, hmin 1 p.2 ((hAe p).1 hx)]
    · exact hnot _ h

/-- Reversing the coordinate along the seam. -/
theorem isOpenEmbedding_seam_neg (he : IsOpenEmbedding e) :
    IsOpenEmbedding fun p : Y × ℝ ↦ e (p.1, -p.2) :=
  he.comp (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)

/-- The line is contractible, so a product with it has the homotopy type of the other factor. -/
def seamHomotopyEquiv (Y : Type) [TopologicalSpace Y] : (Y × ℝ) ≃ₕ Y :=
  ((ContinuousMap.HomotopyEquiv.refl Y).prodCongr
    (ContractibleSpace.hequiv (Y := Unit) (X := ℝ)).some).trans
    (Homeomorph.prodUnique Y Unit).toHomotopyEquiv

variable (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ) (he : IsOpenEmbedding e)
  (hAe : ∀ p, e p ∈ A ↔ p.2 ≤ 0) (hBe : ∀ p, e p ∈ B ↔ 0 ≤ p.2) (hAB : A ∩ B ⊆ range e)

include hA hB hcover he hAe hBe hAB

/-- The open cover given by a seam. -/
theorem exists_seam_cover :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧ Nonempty (A ≃ₕ U) ∧ Nonempty (B ≃ₕ V) ∧
      Nonempty (Y ≃ₕ ↥(U ∩ V)) := by
  have hneg : range (fun p : Y × ℝ ↦ e (p.1, -p.2)) = range e := by
    ext x
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨_, hp⟩, fun ⟨p, hp⟩ ↦ ⟨(p.1, -p.2), by simpa using hp⟩⟩
  refine ⟨A ∪ range e, B ∪ range e, isOpen_union_seam hB hcover he hAB,
    isOpen_union_seam hA (by rwa [union_comm]) he (by rwa [inter_comm]), ?_,
    nonempty_homotopyEquiv_seam hB he hAe hBe hAB, ?_, ?_⟩
  · rw [union_union_union_comm, hcover, univ_union]
  · rw [← hneg]
    exact nonempty_homotopyEquiv_seam hA (isOpenEmbedding_seam_neg he)
      (fun p ↦ by simp [hBe]) (fun p ↦ by simp [hAe]) (by rw [inter_comm, hneg]; exact hAB)
  · rw [show (A ∪ range e) ∩ (B ∪ range e) = range e by
      rw [← inter_union_distrib_right, union_eq_right.2 hAB]]
    exact ⟨(seamHomotopyEquiv Y).symm.trans he.isEmbedding.toHomeomorph.toHomotopyEquiv⟩

/-- The Euler characteristic of two pieces glued along a seam. -/
theorem HasEulerChar.of_seam {a b c : ℤ} (ha : HasEulerChar A a) (hb : HasEulerChar B b)
    (hc : HasEulerChar Y c) : HasEulerChar X (a + b - c) := by
  obtain ⟨U, V, hU, hV, hUV, ⟨eA⟩, ⟨eB⟩, ⟨eY⟩⟩ :=
    exists_seam_cover hA hB hcover he hAe hBe hAB
  exact (ha.of_homotopyEquiv eA).of_cover hU hV hUV (hb.of_homotopyEquiv eB)
    (hc.of_homotopyEquiv eY)

end Seam

/-! ### Subsets -/

/-- The preimage under a homeomorphism, as a space. -/
def preimageHomeomorph (e : X ≃ₜ Y) (S : Set Y) : ↥(e ⁻¹' S) ≃ₜ S :=
  e.subtype fun _ ↦ Iff.rfl

/-- A set inside another, as a subset of it. -/
def subsetHomeomorph {A B : Set X} (h : A ⊆ B) : A ≃ₜ ↥(Subtype.val ⁻¹' A : Set B) where
  toFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A subset of a sum is the sum of its two parts. -/
def sumSetHomeomorph (S : Set (X ⊕ Y)) : (↥(Sum.inl ⁻¹' S) ⊕ ↥(Sum.inr ⁻¹' S)) ≃ₜ S where
  toFun := Sum.elim (fun x ↦ ⟨Sum.inl x.1, x.2⟩) fun y ↦ ⟨Sum.inr y.1, y.2⟩
  invFun p := match p with
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
    | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
  left_inv := by rintro (a | b) <;> rfl
  right_inv := by rintro ⟨x | y, h⟩ <;> rfl
  continuous_toFun := Continuous.sumElim (by fun_prop) (by fun_prop)
  continuous_invFun := by
    refine continuous_def.2 fun s hs ↦ ?_
    obtain ⟨h₁, h₂⟩ := isOpen_sum_iff.1 hs
    obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 h₁
    obtain ⟨Q, hQ, hQ'⟩ := isOpen_induced_iff.1 h₂
    refine isOpen_induced_iff.2 ⟨Sum.inl '' O ∪ Sum.inr '' Q,
      (isOpenMap_inl _ hO).union (isOpenMap_inr _ hQ), ?_⟩
    ext ⟨x | y, h⟩
    · simpa using Set.ext_iff.1 hO' ⟨x, h⟩
    · simpa using Set.ext_iff.1 hQ' ⟨y, h⟩

/-- In a space glued along a seam a clopen subset has the sum of the Euler characteristics of its
two parts, less that of its part in the seam. -/
theorem HasEulerChar.of_seam_clopen {A B : Set X} {e : Y × ℝ → X} (hA : IsClosed A)
    (hB : IsClosed B) (hcover : A ∪ B = univ) (he : IsOpenEmbedding e)
    (hAe : ∀ p, e p ∈ A ↔ p.2 ≤ 0) (hBe : ∀ p, e p ∈ B ↔ 0 ≤ p.2) (hAB : A ∩ B ⊆ range e)
    {S : Set X} (hS : IsClopen S) {a b c : ℤ} (ha : HasEulerChar ↥(Subtype.val ⁻¹' S : Set A) a)
    (hb : HasEulerChar ↥(Subtype.val ⁻¹' S : Set B) b) (hc : HasEulerChar ↥{y | e (y, 0) ∈ S} c) :
    HasEulerChar S (a + b - c) := by
  set SY := {y | e (y, 0) ∈ S} with hSY
  have hSYc : IsClopen SY :=
    hS.preimage (he.continuous.comp (continuous_id.prodMk continuous_const))
  have hline : ∀ p : Y × ℝ, e p ∈ S ↔ p.1 ∈ SY := fun p ↦ by
    have h : IsPreconnected (range fun t : ℝ ↦ e (p.1, t)) :=
      isPreconnected_range (by fun_prop)
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · exact h.subset_isClopen hS ⟨e p, ⟨p.2, rfl⟩, hp⟩ ⟨0, rfl⟩
    · exact h.subset_isClopen hS ⟨e (p.1, 0), ⟨0, rfl⟩, hp⟩ ⟨p.2, rfl⟩
  let e' : ↥SY × ℝ → S := fun p ↦ ⟨e (p.1.1, p.2), (hline _).2 p.1.2⟩
  have he' : IsOpenEmbedding e' := by
    refine (IsOpenEmbedding.of_comp_iff e' hS.isOpen.isOpenEmbedding_subtypeVal).1 ?_
    exact he.comp (hSYc.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  let inter : ∀ T : Set X, ↥(Subtype.val ⁻¹' S : Set T) ≃ₜ ↥(Subtype.val ⁻¹' T : Set S) := fun T ↦
    { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine HasEulerChar.of_seam (A := (Subtype.val ⁻¹' A : Set S)) (B := Subtype.val ⁻¹' B) (e := e')
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
    (by rw [← preimage_union, hcover, preimage_univ]) he' (fun p ↦ hAe _) (fun p ↦ hBe _)
    (fun x hx ↦ ?_) (ha.of_homeomorph (inter A)) (hb.of_homeomorph (inter B)) hc
  obtain ⟨p, hp⟩ := hAB hx
  exact ⟨(⟨p.1, (hline p).1 (hp ▸ x.2)⟩, p.2), Subtype.ext hp⟩

end Canon

end
