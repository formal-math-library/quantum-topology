import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SmallChains
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Odd maps on spaces with nested contractible sets

A Borsuk–Ulam theorem: if a space with an involution has contractible sets `S 0 ⊆ ⋯ ⊆ S 3`, each
mapped into the next, every odd map to `ℝ³` has a zero. Filling cycles in them gives chains `a`,
`e`, `u`, `b` with `∂e = ιa - a`, `∂u = e + ιe` and `∂b = ιu - u`; if there were no zero, counting
the fine simplices with alternating labels, a coordinate of largest size and its sign, would give
`1 = 0` modulo two as in Tucker's lemma.

## Main results

* `Canon.exists_eq_zero_of_odd`
-/

noncomputable section

open Set

namespace Canon

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-- Opposite labels: the same coordinate with the other sign. -/
private def oppLabel (x : Fin 3 × Bool) : Fin 3 × Bool := (x.1, !x.2)

/-- A positive label. -/
private def altZero (v : Fin 1 → Fin 3 × Bool) : Bool := (v 0).2

/-- Two alternating labels, the first positive. -/
private def altOne (v : Fin 2 → Fin 3 × Bool) : Bool :=
  ((v 0).2 && !(v 1).2 && decide ((v 0).1 < (v 1).1)) ||
    ((v 1).2 && !(v 0).2 && decide ((v 1).1 < (v 0).1))

/-- Three alternating labels, the first positive. -/
private def altTwo (v : Fin 3 → Fin 3 × Bool) : Bool :=
  (v 0 == (0, true) || v 1 == (0, true) || v 2 == (0, true)) &&
    (v 0 == (1, false) || v 1 == (1, false) || v 2 == (1, false)) &&
      (v 0 == (2, true) || v 1 == (2, true) || v 2 == (2, true))

private theorem altZero_faces : ∀ a b : Fin 3 × Bool, b ≠ oppLabel a →
    xor (altZero ![b]) (altZero ![a]) =
      xor (altOne ![a, b]) (altOne ![oppLabel a, oppLabel b]) := by
  decide +kernel

private theorem altOne_faces : ∀ a b c : Fin 3 × Bool,
    b ≠ oppLabel a → c ≠ oppLabel a → c ≠ oppLabel b →
      xor (xor (altOne ![b, c]) (altOne ![a, c])) (altOne ![a, b]) =
        xor (altTwo ![a, b, c]) (altTwo ![oppLabel a, oppLabel b, oppLabel c]) := by
  decide +kernel

private theorem altTwo_faces : ∀ a b : Fin 3 × Bool, b ≠ oppLabel a →
    ∀ c : Fin 3 × Bool, c ≠ oppLabel a → c ≠ oppLabel b →
      ∀ d : Fin 3 × Bool, d ≠ oppLabel a → d ≠ oppLabel b → d ≠ oppLabel c →
        xor (xor (xor (altTwo ![b, c, d]) (altTwo ![a, c, d]))
        (altTwo ![a, b, d])) (altTwo ![a, b, c]) = false := by
  decide +kernel

/-- A truth value modulo two. -/
private def toBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem toBit_xor : ∀ a b : Bool, toBit (xor a b) = toBit a + toBit b := by decide

/-- The labels of the vertices of a simplex. -/
private def vertexLabels (L : X → Fin 3 × Bool) (σ : SingularSimplex X k) :
    Fin (k + 1) → Fin 3 × Bool :=
  fun j => L (σ (simplexVertex j))

private theorem vertexLabels_face (L : X → Fin 3 × Bool) (σ : SingularSimplex X (k + 1))
    (i : Fin (k + 2)) : vertexLabels L (σ.face i) = vertexLabels L σ ∘ i.succAbove :=
  funext fun _ => congrArg (fun t => L (σ t)) (stdSimplex.map_vertex _ _)

/-- The count modulo two of the simplices of a chain with given labels. -/
private def labelCount (L : X → Fin 3 × Bool) (P : (Fin (k + 1) → Fin 3 × Bool) → Bool) :
    singularChains X k →+ ZMod 2 :=
  evalChain fun σ => toBit (P (vertexLabels L σ))

private theorem labelCount_boundary_toChain (L : X → Fin 3 × Bool)
    (P : (Fin (k + 1) → Fin 3 × Bool) → Bool) (σ : SingularSimplex X (k + 1)) :
    labelCount L P (singularBoundary X k σ.toChain) =
      ∑ i : Fin (k + 2), toBit (P (vertexLabels L σ ∘ i.succAbove)) := by
  rw [singularBoundary_toChain, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, labelCount, evalChain_toChain, vertexLabels_face, zsmul_eq_mul]
  push_cast
  rw [show (-1 : ZMod 2) = 1 from rfl, one_pow, one_mul]

private theorem labelCount_pushChain {L : X → Fin 3 × Bool} {T : C(X, X)}
    (hL : ∀ x, L (T x) = oppLabel (L x)) (P : (Fin (k + 1) → Fin 3 × Bool) → Bool)
    (c : singularChains X k) :
    labelCount L P (pushChain T k c) = labelCount L (fun v => P (oppLabel ∘ v)) c :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (labelCount L P).comp (pushChain T k)) (g := labelCount L fun v => P (oppLabel ∘ v))
    fun σ => by
      simp only [AddMonoidHom.comp_apply, pushChain_toChain, labelCount, evalChain_toChain]
      exact congrArg (fun v => toBit (P v)) (funext fun j => hL (σ (simplexVertex j)))) c

/-- On chains of fine simplices, the count of a pattern on the boundary is the count of the next
pattern on the chain and on its image. -/
private theorem labelCount_boundary {L : X → Fin 3 × Bool} {T : C(X, X)}
    (hL : ∀ x, L (T x) = oppLabel (L x)) {U : X → Set X}
    (hU : ∀ x, ∀ y ∈ U x, ∀ y' ∈ U x, L y' ≠ oppLabel (L y))
    (P : (Fin (k + 1) → Fin 3 × Bool) → Bool) (Q : (Fin (k + 2) → Fin 3 × Bool) → Bool)
    (hPQ : ∀ v : Fin (k + 2) → Fin 3 × Bool, (∀ i j, v j ≠ oppLabel (v i)) →
      ∑ i : Fin (k + 2), toBit (P (v ∘ i.succAbove)) = toBit (Q v) + toBit (Q (oppLabel ∘ v)))
    {c : singularChains X (k + 1)} (hc : c ∈ smallChains U (k + 1)) :
    labelCount L P (singularBoundary X k c) =
      labelCount L Q c + labelCount L Q (pushChain T (k + 1) c) := by
  let f := (labelCount L P).comp (singularBoundary X k)
  let g := labelCount L Q + (labelCount L Q).comp (pushChain T (k + 1))
  refine chainsOf_le (H := f.eqLocus g) ?_ hc
  rintro σ ⟨x, hx⟩
  change f σ.toChain = g σ.toChain
  simp only [f, g, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
  rw [labelCount_boundary_toChain, labelCount_pushChain hL, labelCount, labelCount,
    evalChain_toChain, evalChain_toChain]
  exact hPQ _ fun i j => hU x _ (hx ⟨_, rfl⟩) _ (hx ⟨_, rfl⟩)

/-- On a space with an involution and nested contractible sets, each mapped into the next, every
odd map to `ℝ³` has a zero. -/
theorem exists_eq_zero_of_odd (T : C(X, X)) (hT : ∀ x, T (T x) = x) (S : Fin 4 → Set X)
    (hS : ∀ i, ContractibleSpace (S i))
    (hsub : ∀ i : Fin 3, S i.castSucc ⊆ S i.succ)
    (hmap : ∀ i : Fin 3, MapsTo T (S i.castSucc) (S i.succ))
    (g : C(X, Fin 3 → ℝ)) (hg : ∀ x, g (T x) = -g x) : ∃ x, g x = 0 := by
  by_contra hne
  push Not at hne
  classical
  choose top htop using fun w : Fin 3 → ℝ => Finite.exists_max w
  let m : X → Fin 3 := fun x => top fun i => |g x i|
  have hm : ∀ x i, |g x i| ≤ |g x (m x)| := fun x i => htop (fun j => |g x j|) i
  have hpos : ∀ x, 0 < |g x (m x)| := fun x => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hne x)
    exact (abs_pos.2 hi).trans_le (hm x i)
  let L : X → Fin 3 × Bool := fun x => (m x, decide (0 < g x (m x)))
  have hL : ∀ x, L (T x) = oppLabel (L x) := fun x => by
    have hmT : m (T x) = m x := congrArg top (funext fun i => by rw [hg, Pi.neg_apply, abs_neg])
    simp only [L, oppLabel, hmT, hg, Pi.neg_apply, Left.neg_pos_iff]
    rw [Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy (g x (m x)) 0 with h | h | h
    · simp [h, h.le]
    · simpa [h] using hpos x
    · simp [h, h.le]
  -- near each point no two labels are opposite
  let U : X → Set X := fun x => {y | ∀ i, |g y i - g x i| < |g x (m x)| / 2}
  have hUo : ∀ x, IsOpen (U x) := fun x => by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (((continuous_apply i).comp g.continuous).sub continuous_const).abs continuous_const
  have hcover : ∀ x, ∃ i, x ∈ U i := fun x => ⟨x, fun i => by simpa using hpos x⟩
  have hU : ∀ x, ∀ y ∈ U x, ∀ y' ∈ U x, L y' ≠ oppLabel (L y) := by
    intro x y hy y' hy' h
    simp only [L, oppLabel, Prod.mk.injEq] at h
    have hbig : ∀ z ∈ U x, |g x (m x)| / 2 < |g z (m z)| := fun z hz => by
      have h1 := hm z (m x)
      have h2 := abs_sub_abs_le_abs_sub (g x (m x)) (g z (m x))
      rw [abs_sub_comm] at h2
      linarith [hz (m x)]
    have b1 := hbig y hy
    have b2 := hbig y' hy'
    obtain ⟨h1, h⟩ := h
    rw [h1] at h b2
    have c1 := abs_lt.1 (hy (m y))
    have c2 := abs_lt.1 (hy' (m y))
    by_cases hs : 0 < g y (m y)
    · simp [hs] at h
      rw [abs_of_pos hs] at b1
      rw [abs_of_nonpos h] at b2
      linarith
    · simp [hs] at h
      rw [abs_of_nonpos (not_lt.1 hs)] at b1
      rw [abs_of_pos h] at b2
      linarith
  -- the chains
  obtain ⟨⟨x₀, hx₀⟩⟩ := (inferInstance : Nonempty (S 0))
  set a := SingularSimplex.toChain (ContinuousMap.const _ x₀ : SingularSimplex X 0) with ha
  have hTT : ∀ {j : ℕ} (c : singularChains X j), pushChain T j (pushChain T j c) = c := fun c => by
    rw [← pushChain_comp, show T.comp T = ContinuousMap.id X from ContinuousMap.ext hT,
      pushChain_id]
  have hfill : ∀ (i : Fin 4) {j : ℕ} (z : singularChains X j), z ∈ reducedCycles X j →
      z ∈ chainsWithin (S i) j →
      ∃ w ∈ chainsWithin (S i) (j + 1), singularBoundary X j w = z := fun i {j} z hz hzS => by
    obtain ⟨z', rfl⟩ := exists_pushChain_eq hzS
    have := hS i
    have := subsingleton_reducedHomology_of_contractible (X := S i) (n := j)
    obtain ⟨w, hw⟩ := mem_reducedBoundaries.1 (reducedClass_eq_zero.1
      (Subsingleton.elim (reducedClass ⟨z', mem_reducedCycles_of_pushChain hz⟩) 0))
    exact ⟨pushChain (subtypeInclusion (S i)) (j + 1) w,
      pushChain_mem _ (fun t => t.2) _, by rw [← pushChain_singularBoundary, hw]⟩
  have hnext : ∀ (i : Fin 3) {j : ℕ} {c : singularChains X j},
      c ∈ chainsWithin (S i.castSucc) j →
        c ∈ chainsWithin (S i.succ) j ∧ pushChain T j c ∈ chainsWithin (S i.succ) j :=
    fun i {_} {_} hc => ⟨chainsWithin_mono (hsub i) hc, pushChain_mem_chainsWithin T (hmap i) hc⟩
  have ha0 : a ∈ chainsWithin (S (Fin.castSucc 0)) 0 :=
    toChain_mem_chainsOf (range_subset_iff.2 fun _ => hx₀)
  obtain ⟨e, heS, he⟩ := hfill 1 (pushChain T 0 a - a)
    (show chainAugmentation X _ = 0 by rw [map_sub, chainAugmentation_pushChain, sub_self])
    (sub_mem (hnext 0 ha0).2 (hnext 0 ha0).1)
  obtain ⟨u, huS, hu⟩ := hfill 2 (e + pushChain T 1 e) (show singularBoundary X 0 _ = 0 by
    rw [map_add, ← pushChain_singularBoundary, he, map_sub, hTT]
    abel) (add_mem (hnext 1 heS).1 (hnext 1 heS).2)
  obtain ⟨b, -, hb⟩ := hfill 3 (pushChain T 2 u - u) (show singularBoundary X 1 _ = 0 by
    rw [map_sub, ← pushChain_singularBoundary, hu, map_add, hTT]
    abel) (sub_mem (hnext 2 huS).2 (hnext 2 huS).1)
  obtain ⟨r, ⟨he', hu'⟩, hb'⟩ := (((eventually_iterate_subdivideChain_mem hUo hcover e).and
    (eventually_iterate_subdivideChain_mem hUo hcover u)).and
      (eventually_iterate_subdivideChain_mem hUo hcover b)).exists
  have hsT : ∀ {j : ℕ} (c : singularChains X j),
      (subdivideChain X j)^[r] (pushChain T j c) = pushChain T j ((subdivideChain X j)^[r] c) :=
    fun c => Function.Semiconj.iterate_right
      (fun c' => (subdivideChain_pushChain T c').symm) r c |>.symm
  have hs0 : ∀ c : singularChains X 0, (subdivideChain X 0)^[r] c = c :=
    fun c => Function.iterate_fixed (subdivideChain_zero c) r
  have k0 := labelCount_boundary hL hU altZero altOne (fun v hv => by
    simp only [Nat.reduceAdd, Fin.sum_univ_two, ← toBit_xor]
    refine congrArg toBit ?_
    exact altZero_faces (v 0) (v 1) (hv _ _)) he'
  have k1 := labelCount_boundary hL hU altOne altTwo (fun v hv => by
    simp only [Nat.reduceAdd, Fin.sum_univ_three, ← toBit_xor]
    refine congrArg toBit ?_
    exact altOne_faces (v 0) (v 1) (v 2) (hv _ _) (hv _ _) (hv _ _)) hu'
  have k2 := labelCount_boundary hL hU altTwo (fun _ => false) (fun v hv => by
    simp only [Nat.reduceAdd, Fin.sum_univ_four, ← toBit_xor]
    refine congrArg toBit ?_
    exact altTwo_faces (v 0) (v 1) (hv _ _) (v 2) (hv _ _) (hv _ _) (v 3) (hv _ _) (hv _ _)
      (hv _ _)) hb'
  rw [singularBoundary_iterate_subdivideChain, he, hs0, map_sub, CharTwo.sub_eq_add] at k0
  rw [singularBoundary_iterate_subdivideChain, hu, iterate_map_add, hsT, map_add, ← k0] at k1
  rw [singularBoundary_iterate_subdivideChain, hb, iterate_map_sub, hsT, map_sub,
    CharTwo.sub_eq_add, add_comm, ← k1] at k2
  have hzero : ∀ c : singularChains X 3, labelCount L (fun _ => false) c = 0 := fun c =>
    DFunLike.congr_fun (singularChains_addHom_ext (f := labelCount L fun _ => false) (g := 0)
      fun σ => (evalChain_toChain _ σ).trans rfl) c
  rw [labelCount_pushChain hL, ha, hzero, hzero, add_zero] at k2
  simp only [labelCount, evalChain_toChain, altZero, Function.comp_apply, vertexLabels,
    oppLabel, ContinuousMap.const_apply] at k2
  revert k2
  cases (L x₀).2 <;> decide

end Canon

end
