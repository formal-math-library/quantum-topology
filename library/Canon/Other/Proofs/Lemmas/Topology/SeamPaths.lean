import Canon.Other.Proofs.Lemmas.Topology.TwoSidedLift
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Subpath

/-!
# Paths in a set cut by a two-sided seam

Let a space `X` be the union of two closed halves along a compact two-sided seam `C`, and let a
set `S` be cut nicely by `C`, for instance by containing a strip about `S ∩ C`. A path in `S` is
homotopic in `S` to a word of paths in the halves with junctions in the seam. Call a piece of such a
word returning if it is homotopic in `X` into the seam; if every returning piece can be pushed in
`S` into the seam, then a path in `S` that is homotopic in `X` into a half is homotopic in `S` into
that half. This is Britton's lemma for the walls in a simply connected covering. Paths of `S` may be
compared by any relation compatible with composition that is finer than homotopy in `X`.

## Main results

* `Canon.SeamPaths.exists_word`
* `Canon.SeamPaths.exists_nhds_hasWords`
* `Canon.SeamPaths.exists_rel_mem_half`
* `Canon.SeamPaths.not_isPast_both`
* `Canon.SeamPaths.exists_path_homotopic`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic.Quotient (mk trans_assoc refl_trans trans_refl mk_trans mk_refl mk_map)

namespace Canon.SeamPaths

variable {X : Type*} [TopologicalSpace X] {S C : Set X} {H : Bool → Set X}

/-- The sign of the height in each half. -/
def sideSign (s : Bool) : ℝ := bif s then 1 else -1

theorem sideSign_not (s : Bool) : sideSign (!s) = -sideSign s := by
  cases s <;> simp [sideSign]

/-- The inclusion of the set. -/
def incl (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of a composite of classes of paths. -/
theorem map_incl_trans {a b e : S} (q : Path.Homotopic.Quotient a b)
    (r : Path.Homotopic.Quotient b e) :
    (q.trans r).map (incl S) = (q.map (incl S)).trans (r.map (incl S)) := by
  induction q, r using Path.Homotopic.Quotient.ind₂ with | _ γ δ =>
  simp only [← mk_trans, ← mk_map, Path.map_trans]

variable (S C H) in
/-- `Word n s e q`: the class `q` is a word with `n` junctions in the seam, whose pieces lie by
turns in the two halves, the first in half `s` and the last in half `e`. -/
inductive Word : ℕ → Bool → Bool → ∀ {a b : S}, Path.Homotopic.Quotient a b → Prop
  | one {s : Bool} {a b : S} (γ : Path a b) (h : ∀ t, (γ t : X) ∈ H s) : Word 0 s s (mk γ)
  | cons {n : ℕ} {s e : Bool} {a m b : S} (γ : Path a m) (h : ∀ t, (γ t : X) ∈ H s)
      (hm : (m : X) ∈ C) {q : Path.Homotopic.Quotient m b} (w : Word n (!s) e q) :
      Word (n + 1) s e ((mk γ).trans q)

theorem trans_mem {s : Bool} {a m b : S} (γ : Path a m) (δ : Path m b)
    (hγ : ∀ t, (γ t : X) ∈ H s) (hδ : ∀ t, (δ t : X) ∈ H s) (t : I) :
    ((γ.trans δ) t : X) ∈ H s := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hγ _, hδ _]

/-- A path in the first half joins the first piece. -/
theorem Word.prepend {n : ℕ} {s e : Bool} {a m b : S} {γ : Path a m}
    (h : ∀ t, (γ t : X) ∈ H s) {q : Path.Homotopic.Quotient m b} (w : Word S C H n s e q) :
    Word S C H n s e ((mk γ).trans q) := by
  cases w with
  | one δ hδ =>
    rw [← mk_trans]
    exact .one _ (trans_mem _ _ h hδ)
  | cons δ hδ hm w =>
    rw [← trans_assoc, ← mk_trans]
    exact .cons _ (trans_mem _ _ h hδ) hm w

/-- Words that meet in a half are composed. -/
theorem Word.trans {n k : ℕ} {s u e : Bool} {a m b : S} {q : Path.Homotopic.Quotient a m}
    (w : Word S C H n s u q) {r : Path.Homotopic.Quotient m b} (w' : Word S C H k u e r) :
    Word S C H (k + n) s e (q.trans r) := by
  induction w with
  | one γ h => simpa using w'.prepend h
  | cons γ h hm w ih =>
    rw [trans_assoc]
    exact .cons γ h hm (ih w')

variable (S C H) in
/-- A class that is a word between any halves of its ends. -/
def HasWords {a b : S} (q : Path.Homotopic.Quotient a b) : Prop :=
  ∀ s e, (a : X) ∈ H s → (b : X) ∈ H e → ∃ n, Word S C H n s e q

/-- The inclusion of a subset into a larger one, on classes of paths, is the inclusion on images. -/
theorem map_incl_inclusion {S' : Set X} (h : S ⊆ S') {a b : S}
    (q : Path.Homotopic.Quotient a b) :
    (q.map (ContinuousMap.inclusion h)).map (incl S') = q.map (incl S) := by
  induction q using Path.Homotopic.Quotient.ind with | _ γ => rfl

/-- A word stays one in a larger set. -/
theorem Word.inclusion {S' : Set X} (h : S ⊆ S') {n : ℕ} {s e : Bool} {a b : S}
    {q : Path.Homotopic.Quotient a b} (w : Word S C H n s e q) :
    Word S' C H n s e (q.map (ContinuousMap.inclusion h)) := by
  induction w with
  | one γ hγ => exact .one (γ.map (ContinuousMap.inclusion h).continuous) hγ
  | @cons n s e a m b γ hγ hm q w ih =>
    induction q using Path.Homotopic.Quotient.ind with | _ δ =>
    have := Word.cons (S := S') (γ.map (ContinuousMap.inclusion h).continuous) hγ hm ih
    simp only [← mk_trans, ← mk_map, ← Path.map_trans] at this ⊢
    exact this

/-- Renaming the ends keeps words. -/
theorem hasWords_cast {a b a' b' : S} (ha : a' = a) (hb : b' = b) (γ : Path a b)
    (h : HasWords S C H (mk γ)) : HasWords S C H (mk (γ.cast ha hb)) := by
  subst ha hb
  exact h

section Halves

variable (hH : H true ∪ H false = univ) (hHC : H true ∩ H false ⊆ C)

omit [TopologicalSpace X] in
include hH in
theorem mem_or_mem (z : X) : ∃ s, z ∈ H s := by
  rcases (hH ▸ mem_univ z : z ∈ H true ∪ H false) with h | h
  exacts [⟨_, h⟩, ⟨_, h⟩]

omit [TopologicalSpace X] in
include hHC in
theorem mem_seam {z : X} {s e : Bool} (hne : s ≠ e) (hs : z ∈ H s) (he : z ∈ H e) : z ∈ C := by
  cases s <;> cases e <;> simp at hne
  exacts [hHC ⟨he, hs⟩, hHC ⟨hs, he⟩]

include hHC in
/-- A path in one half is a word between any halves of its ends. -/
theorem hasWords_of_mem {u : Bool} {a b : S} (γ : Path a b) (h : ∀ t, (γ t : X) ∈ H u) :
    HasWords S C H (mk γ) := by
  intro s e ha hb
  have ha' : (a : X) ∈ H u := γ.source ▸ h 0
  have hb' : (b : X) ∈ H u := γ.target ▸ h 1
  obtain ⟨n, hn⟩ : ∃ n, Word S C H n u e (mk γ) := by
    by_cases hue : u = e
    · subst hue
      exact ⟨0, .one γ h⟩
    · refine ⟨1, ?_⟩
      rw [← trans_refl (mk γ), ← mk_refl]
      refine .cons γ h (mem_seam hHC hue hb' hb) ?_
      obtain rfl : e = !u := by cases u <;> cases e <;> simp_all
      exact .one _ fun _ => hb
  by_cases hsu : s = u
  · exact ⟨n, hsu ▸ hn⟩
  · refine ⟨n + 1, ?_⟩
    rw [← refl_trans (mk γ), ← mk_refl]
    refine .cons _ (fun _ => ha) (mem_seam hHC hsu ha ha') ?_
    obtain rfl : u = !s := by cases u <;> cases s <;> simp_all
    exact hn

include hH in
/-- Composites of words are words. -/
theorem HasWords.trans {a m b : S} {q : Path.Homotopic.Quotient a m}
    {r : Path.Homotopic.Quotient m b} (hq : HasWords S C H q) (hr : HasWords S C H r) :
    HasWords S C H (q.trans r) := by
  intro s e ha hb
  obtain ⟨u, hu⟩ := mem_or_mem hH (m : X)
  obtain ⟨n, hn⟩ := hq s u ha hu
  obtain ⟨k, hk⟩ := hr u e hu hb
  exact ⟨k + n, hn.trans hk⟩

include hH hHC in
/-- Near a point of the seam with a neighbourhood of null loops, at which both halves of the set
are locally path connected, the paths are words. -/
theorem exists_nhds_hasWords {z : S} (hzH : ∀ s, (z : X) ∈ H s)
    [∀ s, LocallyPathConnectedSpace ((Subtype.val ⁻¹' H s : Set S))] {N : Set S} (hN : N ∈ 𝓝 z)
    (hnull : ∀ (a : S) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a)) :
    ∃ W : Set S, IsOpen W ∧ z ∈ W ∧
      ∀ {a b : S} (γ : Path a b), (∀ t, γ t ∈ W) → HasWords S C H (mk γ) := by
  have hjoin : ∀ s, ∃ O : Set S, IsOpen O ∧ z ∈ O ∧ ∀ w ∈ O, (w : X) ∈ H s →
      ∃ P : Path w z, ∀ t, P t ∈ N ∧ (P t : X) ∈ H s := by
    intro s
    let z' : (Subtype.val ⁻¹' H s : Set S) := ⟨z, hzH s⟩
    have hnh : pathComponentIn (Subtype.val ⁻¹' N) z' ∈ 𝓝 z' :=
      pathComponentIn_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds hN)
    rw [nhds_subtype_eq_comap, mem_comap] at hnh
    obtain ⟨O, hO, hsub⟩ := hnh
    obtain ⟨O', hO'O, hO', hzO'⟩ := mem_nhds_iff.1 hO
    refine ⟨O', hO', hzO', fun w hw hwH => ?_⟩
    obtain ⟨P, hP⟩ := (hsub (show (⟨w, hwH⟩ : (Subtype.val ⁻¹' H s : Set S)) ∈ _ from hO'O hw))
    exact ⟨(P.map continuous_subtype_val).symm,
      fun t => ⟨hP (unitInterval.symm t), (P (unitInterval.symm t)).2⟩⟩
  choose O hO hzO hjoin using hjoin
  refine ⟨interior N ∩ (O true ∩ O false), isOpen_interior.inter ((hO _).inter (hO _)),
    ⟨mem_interior_iff_mem_nhds.2 hN, hzO _, hzO _⟩, fun {a b} γ hγ => ?_⟩
  have hend : ∀ t : I, ∃ (u : Bool) (P : Path (γ t) z), ∀ r, P r ∈ N ∧ (P r : X) ∈ H u := by
    intro t
    obtain ⟨u, hu⟩ := mem_or_mem hH (γ t : X)
    exact ⟨u, hjoin u _ (by cases u; exacts [(hγ t).2.2, (hγ t).2.1]) hu⟩
  obtain ⟨u, P, hP⟩ := hend 0
  obtain ⟨v, Q, hQ⟩ := hend 1
  let P' := P.cast γ.source.symm rfl
  let Q' := Q.cast γ.target.symm rfl
  have hw := (hasWords_of_mem hHC P' fun t => (hP t).2).trans hH
    (hasWords_of_mem hHC Q'.symm fun t => (hQ (unitInterval.symm t)).2)
  have hloop := hnull a (γ.trans (P'.trans Q'.symm).symm) (by
    rw [Path.trans_range, Path.symm_range, Path.trans_range, Path.symm_range]
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩)
    exacts [interior_subset (hγ t).1, (hP t).1, (hQ t).1])
  rw [← mk_trans] at hw
  convert hw using 1
  have h := Path.Homotopic.Quotient.eq.2 hloop
  rw [mk_trans, Path.Homotopic.Quotient.mk_symm, mk_refl] at h
  rw [← trans_refl (mk γ), ← Path.Homotopic.Quotient.symm_trans (mk (P'.trans Q'.symm)),
    ← trans_assoc, h, refl_trans]

end Halves

section Decomposition

variable [T2Space X] {Y : Type*} [TopologicalSpace Y] {e : Y × Ioo (-1 : ℝ) 1 → S}
  (hcl : ∀ s, IsClosed (H s)) (hH : H true ∪ H false = univ) (hHC : H true ∩ H false ⊆ C)
  (hC : IsClosed C) (he : IsOpenEmbedding e) (heC : ∀ z : S, (z : X) ∈ C → z ∈ range e)
  (heH : ∀ (s : Bool) (w : Y × Ioo (-1 : ℝ) 1), 0 ≤ sideSign s * (w.2 : ℝ) → (e w : X) ∈ H s)

/-- A segment of the real interval. -/
def ray (t : Ioo (-1 : ℝ) 1) : Path (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) t where
  toFun u := ⟨(u : ℝ) * t, abs_lt.1 (by
    rw [abs_mul, abs_of_nonneg u.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) u.2.2).trans_lt (abs_lt.2 t.2))⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (zero_mul _)
  target' := Subtype.ext (one_mul _)

omit [T2Space X] in
include hHC he heH hH in
/-- A path in the strip about the seam is a word. -/
theorem hasWords_of_range_subset {a b : S} (γ : Path a b) (h : ∀ t, γ t ∈ range e) :
    HasWords S C H (mk γ) := by
  let q : I → Y × Ioo (-1 : ℝ) 1 := fun t => (h t).choose
  have hq : ∀ t, e (q t) = γ t := fun t => (h t).choose_spec
  have hqc : Continuous q := he.isInducing.continuous_iff.2 (by
    simpa [Function.comp_def, hq] using γ.continuous)
  let A : Path (q 0).1 (q 1).1 := ⟨⟨fun t => (q t).1, hqc.fst⟩, rfl, rfl⟩
  let B : Path (q 0).2 (q 1).2 := ⟨⟨fun t => (q t).2, hqc.snd⟩, rfl, rfl⟩
  have hvert : ∀ (y : Y) (t : Ioo (-1 : ℝ) 1),
      HasWords S C H (mk (((Path.refl y).prod (ray t)).map he.continuous)) ∧
      HasWords S C H (mk (((Path.refl y).prod (ray t).symm).map he.continuous)) := by
    intro y t
    obtain ⟨s, hs⟩ : ∃ s, 0 ≤ sideSign s * (t : ℝ) := by
      rcases le_total 0 (t : ℝ) with ht | ht
      exacts [⟨true, by simpa [sideSign] using ht⟩, ⟨false, by simpa [sideSign] using ht⟩]
    have hmem : ∀ u : I, (e (y, ray t u) : X) ∈ H s := fun u => heH s _ (by
      show 0 ≤ sideSign s * ((u : ℝ) * t)
      rw [mul_left_comm]
      exact mul_nonneg u.2.1 hs)
    exact ⟨hasWords_of_mem hHC _ (u := s) hmem,
      hasWords_of_mem hHC _ (u := s) fun u => hmem (unitInterval.symm u)⟩
  have hflat : HasWords S C H (mk ((A.prod (Path.refl ⟨0, by simp⟩)).map he.continuous)) :=
    hasWords_of_mem hHC _ (u := true) fun u => heH true _ (by
      show (0 : ℝ) ≤ sideSign true * 0
      rw [mul_zero])
  have hwords := ((hvert (q 0).1 (q 0).2).2.trans hH hflat).trans hH (hvert (q 1).1 (q 1).2).1
  rw [← mk_trans, ← mk_trans, ← Path.map_trans, ← Path.map_trans,
    Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans] at hwords
  have hhom : (((Path.refl _).trans A).trans (Path.refl _)).prod
      (((ray (q 0).2).symm.trans (Path.refl _)).trans (ray (q 1).2)) |>.Homotopic (A.prod B) := by
    have : ContractibleSpace (Ioo (-1 : ℝ) 1) :=
      (convex_Ioo (-1 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have hA : (((Path.refl _).trans A).trans (Path.refl _)).Homotopic A :=
      ⟨(Path.Homotopy.transRefl _).trans (Path.Homotopy.reflTrans A)⟩
    obtain ⟨K⟩ := hA
    obtain ⟨K'⟩ := SimplyConnectedSpace.paths_homotopic
      (((ray (q 0).2).symm.trans (Path.refl _)).trans (ray (q 1).2)) B
    exact ⟨Path.Homotopic.prodHomotopy K K'⟩
  rw [Path.Homotopic.Quotient.eq.2 (hhom.map ⟨e, he.continuous⟩)] at hwords
  have hw := hasWords_cast ((hq 0).trans γ.source).symm ((hq 1).trans γ.target).symm _ hwords
  convert hw using 2
  ext t
  exact congrArg Subtype.val (hq t).symm

omit [T2Space X] in
include hC hcl hH hHC in
/-- If the paths near the seam are words, then so is every path in the set. -/
theorem exists_word_of_local
    (hloc : ∀ z : S, (z : X) ∈ C → ∃ W : Set S, IsOpen W ∧ z ∈ W ∧
      ∀ {a b : S} (γ : Path a b), (∀ t, γ t ∈ W) → HasWords S C H (mk γ))
    {a b : S} (γ : Path a b) : HasWords S C H (mk γ) := by
  choose W hW hzW hwords using hloc
  let U : Option {z : S // (z : X) ∈ C} → Set S := fun i =>
    i.elim (Subtype.val ⁻¹' Cᶜ) fun z => W z.1 z.2
  have hU : ∀ i, IsOpen (U i) := by
    rintro (_ | z)
    exacts [hC.isOpen_compl.preimage continuous_subtype_val, hW _ _]
  obtain ⟨t, ht₀, htm, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' U i)
    (fun i => (hU i).preimage γ.continuous) fun u _ => mem_iUnion.2 <| by
      by_cases h : (γ u : X) ∈ C
      exacts [⟨some ⟨γ u, h⟩, hzW _ h⟩, ⟨none, h⟩]
  have hstep : ∀ k, HasWords S C H (mk (γ.subpath (t k) (t (k + 1)))) := fun k => by
    obtain ⟨i, hi⟩ := hsub k
    have hmem : ∀ u, γ.subpath (t k) (t (k + 1)) u ∈ U i := fun u => by
      obtain ⟨v, hv, e⟩ : γ.subpath (t k) (t (k + 1)) u ∈ γ '' uIcc (t k) (t (k + 1)) :=
        γ.range_subpath _ _ ▸ mem_range_self u
      rw [uIcc_of_le (htm (Nat.le_succ k))] at hv
      rw [← e]
      exact hi hv
    rcases i with _ | z
    · -- away from the seam the segment stays in one open half
      have hpre : IsPreconnected (range fun u => (γ.subpath (t k) (t (k + 1)) u : X)) :=
        isPreconnected_range (Path.continuous _).subtype_val
      have hdis : range (fun u => (γ.subpath (t k) (t (k + 1)) u : X)) ∩
          ((H true)ᶜ ∩ (H false)ᶜ) = ∅ := eq_empty_of_forall_notMem fun z ⟨_, h₁, h₂⟩ => by
        obtain ⟨s, hs⟩ := mem_or_mem hH z
        cases s
        exacts [h₂ hs, h₁ hs]
      have hcov : range (fun u => (γ.subpath (t k) (t (k + 1)) u : X)) ⊆
          (H true)ᶜ ∪ (H false)ᶜ := by
        rintro _ ⟨u, rfl⟩
        by_contra h
        simp only [mem_union, mem_compl_iff, not_or, not_not] at h
        exact hmem u (hHC h)
      by_cases h : ∀ u, (γ.subpath (t k) (t (k + 1)) u : X) ∈ H true
      · exact hasWords_of_mem hHC _ h
      obtain ⟨u, hu⟩ := not_forall.1 h
      refine hasWords_of_mem hHC _ (u := false) fun v => by_contra fun hv => ?_
      exact (hpre _ _ (hcl true).isOpen_compl (hcl false).isOpen_compl hcov
        ⟨_, mem_range_self u, hu⟩ ⟨_, mem_range_self v, hv⟩).ne_empty hdis
    · exact hwords z.1 z.2 _ hmem
  have key : ∀ k, HasWords S C H (mk (γ.subpath (t 0) (t k))) := fun k => by
    induction k with
    | zero =>
      rw [Path.subpath_self]
      obtain ⟨s, hs⟩ := mem_or_mem hH (γ (t 0) : X)
      exact hasWords_of_mem hHC _ fun _ => hs
    | succ k ih =>
      rw [← Path.Homotopic.Quotient.eq.2
        ⟨Path.Homotopy.subpathTransSubpath γ (t 0) (t k) (t (k + 1))⟩, mk_trans]
      exact ih.trans hH (hstep k)
  have h := key n
  have h' := hasWords_cast (show a = γ (t 0) by simp [ht₀])
    (show b = γ (t n) by simp [hn n le_rfl]) _ h
  convert h' using 2
  ext u
  simp [Path.subpath, ht₀, hn n le_rfl]

omit [T2Space X] in
include hC hcl hH hHC he heC heH in
/-- Every path in a set with a strip about the seam is a word. -/
theorem exists_word {a b : S} (γ : Path a b) : HasWords S C H (mk γ) :=
  exists_word_of_local hcl hH hHC hC
    (fun z hz => ⟨range e, he.isOpen_range, heC z hz,
      fun γ hγ => hasWords_of_range_subset hH hHC he heH γ hγ⟩) γ

section Covering

variable {c : C × Ioo (-1 : ℝ) 1 → X} (hCc : IsCompact C) (hc : IsOpenEmbedding c)
  (hc0 : ∀ x : C, c (x, ⟨0, by simp⟩) = x)
  (hside : ∀ s, ∀ z ∈ range c, z ∈ H s ↔ 0 ≤ sideSign s * TwoSidedLift.height c z)

omit [T2Space X] in
include hc hc0 hside in
/-- The seam lies in both halves. -/
theorem seam_subset (s : Bool) : C ⊆ H s := fun z hz => by
  have hzN := TwoSidedLift.subset_range hc0 hz
  rw [hside s z hzN, (TwoSidedLift.height_eq_zero_iff hc hc0 hzN).2 hz, mul_zero]

variable {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  [LocallyPathConnectedSpace C] {p : E → X} (hp : IsCoveringMap p)

omit [T2Space X] [LocallyPathConnectedSpace E] in
include hp in
/-- Points of one wall are joined by a path over the seam, and a path over `X` that lifts to one
between them is homotopic to it. -/
theorem exists_path_in_seam {x x' : E} (hx : p x ∈ C)
    (h : x' ∈ connectedComponentIn (p ⁻¹' C) x) (Γ : Path x x') :
    ∃ η : Path (p x) (p x'), (∀ t, η t ∈ C) ∧ (Γ.map hp.continuous).Homotopic η := by
  have : LocallyPathConnectedSpace (p ⁻¹' C) :=
    locallyPathConnectedSpace_of_isLocalHomeomorph
      (((isCoveringMap_iff_isCoveringMapOn_univ.1 hp).mono (subset_univ C)
        ).isCoveringMap_restrictPreimage).isLocalHomeomorph
  have hx' : x' ∈ p ⁻¹' C := connectedComponentIn_subset _ _ h
  rw [connectedComponentIn_eq_image (show x ∈ p ⁻¹' C from hx),
    ← pathComponent_eq_connectedComponent] at h
  obtain ⟨⟨y, hy⟩, ⟨η⟩, rfl⟩ := h
  exact ⟨(η.map continuous_subtype_val).map hp.continuous, fun t => (η t).2,
    (SimplyConnectedSpace.paths_homotopic Γ (η.map continuous_subtype_val)).map ⟨p, hp.continuous⟩⟩

variable {R : ∀ {a b : S}, Path.Homotopic.Quotient a b → Path.Homotopic.Quotient a b → Prop}
  (hrefl : ∀ {a b : S} (q : Path.Homotopic.Quotient a b), R q q)
  (hcongr : ∀ {a m b : S} {q q' : Path.Homotopic.Quotient a m}
    {r r' : Path.Homotopic.Quotient m b}, R q q' → R r r' → R (q.trans r) (q'.trans r'))
  (hret : ∀ (s : Bool) (a b : S), (a : X) ∈ C → (b : X) ∈ C → ∀ α : Path a b,
  (∀ t, (α t : X) ∈ H s) → ∀ β : Path (a : X) b, (∀ t, β t ∈ C) →
  (α.map continuous_subtype_val).Homotopic β →
  ∃ η : Path a b, (∀ t, (η t : X) ∈ C) ∧ R (mk α) (mk η))

variable (c C H p) in
/-- A point reached on the far side of the wall at `x`, on a piece in half `e` ending at `y`. -/
def IsBeyond (x : E) (s e : Bool) (y : E) : Prop :=
  ∀ f : C(E, ℝ), TwoSidedLift.IsSide (C := C) c p x f → ∃ (R Q : Set E) (z : E),
    IsPreconnected R ∧ x ∈ R ∧ z ∈ R ∧ (∀ r ∈ R, 0 ≤ sideSign s * f r) ∧
      0 < sideSign s * f z ∧ p z ∈ C ∧ IsPreconnected Q ∧ z ∈ Q ∧ y ∈ Q ∧ Q ⊆ p ⁻¹' H e

include hCc hc hc0 hside hp hrefl hcongr hret in
/-- A word can be shortened, or it ends beyond the wall where it starts. -/
theorem reduce_or_isBeyond {n : ℕ} {s e : Bool} {a b : S} {q : Path.Homotopic.Quotient a b}
    (w : Word S C H n s e q) (ha : (a : X) ∈ C) (x : p ⁻¹' {(a : X)}) :
    (∀ (a' : S) (γ : Path a' a), (∀ t, (γ t : X) ∈ H (!s)) →
        ∃ k ≤ n, ∃ q', R ((mk γ).trans q) q' ∧ Word S C H k (!s) e q') ∨
      n = 0 ∨ IsBeyond C H c p x s e (hp.monodromy (q.map (incl S)) x) := by
  induction w with
  | one γ h => exact Or.inr (Or.inl rfl)
  | @cons n s e a m b γ h hm q w ih =>
    set γX := γ.map (incl S).continuous
    let x' : p ⁻¹' {(m : X)} := hp.monodromy (mk γX) x
    let L := hp.liftPath γX x (γX.source.trans x.2.symm)
    have hpL : ∀ t, p (L t) = γ t := congrFun (hp.liftPath_lifts _ _ _)
    have hL0 : L 0 = x := hp.liftPath_zero ..
    have hL1 : L 1 = x' := rfl
    have hxC : p x.1 ∈ C := by rw [show p x.1 = a from x.2]; exact ha
    have hx'C : p x'.1 ∈ C := by rw [show p x'.1 = m from x'.2]; exact hm
    have hPside : ∀ r ∈ range L, p r ∈ range c →
        0 ≤ sideSign s * TwoSidedLift.height c (p r) := by
      rintro _ ⟨t, rfl⟩ ht
      exact (hside s _ ht).1 (by rw [hpL]; exact h t)
    by_cases hw : (x' : E) ∈ connectedComponentIn (p ⁻¹' C) x
    · -- the piece returns: push it into the seam
      left
      intro a' γ' hγ'
      let Γ : Path (x : E) x' := ⟨L, hL0, hL1⟩
      obtain ⟨η', hη'C, hη'⟩ := exists_path_in_seam hp hxC hw Γ
      obtain ⟨η, hηC, hη⟩ := hret s a m ha hm γ h (η'.cast x.2.symm x'.2.symm)
        (fun t => hη'C t) (by
          have e : γ.map continuous_subtype_val =
              (Γ.map hp.continuous).cast x.2.symm x'.2.symm := by
            ext t
            exact (hpL t).symm
          rw [e]
          exact hη'.pathCast _ _)
      refine ⟨n, n.le_succ, _, hcongr (hrefl (mk γ')) (hcongr hη (hrefl q)), ?_⟩
      rw [← trans_assoc, ← mk_trans]
      exact w.prepend (trans_mem _ _ hγ' fun t => seam_subset hc hc0 hside _ (hηC t))
    rcases ih hm x' with hred | hbase
    · -- the rest is shortened
      left
      intro a' γ' hγ'
      obtain ⟨k, hk, q', hq', hkw⟩ := hred a γ (by rwa [Bool.not_not])
      rw [Bool.not_not] at hkw
      refine ⟨k + 1, by omega, _, hcongr (hrefl (mk γ')) hq', ?_⟩
      exact .cons γ' hγ' ha (by rwa [Bool.not_not])
    refine Or.inr (Or.inr fun f hf => ?_)
    have hy : hp.monodromy (((mk γ).trans q).map (incl S)) x =
        hp.monodromy (q.map (incl S)) x' := by
      rw [map_incl_trans]
      exact (hp.monodromy_trans_apply _ _ x).trans rfl
    rw [hy]
    have hPpre : IsPreconnected (range L) := isPreconnected_range L.continuous
    have hnn : ∀ r ∈ range L, 0 ≤ sideSign s * f r := fun r hr =>
      TwoSidedLift.IsSide.nonneg hc hc0 hp hf hPpre hPside ⟨0, hL0⟩
        (mem_connectedComponentIn hxC) hr
    have hpos : 0 < sideSign s * f x' := (hnn _ ⟨1, hL1⟩).lt_of_ne fun h0 => hw
      ((hf.1 x').1 ((mul_eq_zero.1 h0.symm).resolve_left (by cases s <;> simp [sideSign])))
    rcases hbase with rfl | hbey
    · cases w with
      | one δ hδ =>
        let M := hp.liftPath (δ.map (incl S).continuous) x' ((Path.source _).trans x'.2.symm)
        refine ⟨range L, range M, x', hPpre, ⟨0, hL0⟩, ⟨1, hL1⟩, hnn, hpos, hx'C,
          isPreconnected_range M.continuous, ⟨0, hp.liftPath_zero ..⟩, ⟨1, rfl⟩, ?_⟩
        rintro _ ⟨t, rfl⟩
        show p (M t) ∈ H _
        rw [show p (M t) = δ t from congrFun (hp.liftPath_lifts _ _ _) t]
        exact hδ t
    obtain ⟨f', hf'⟩ := TwoSidedLift.exists_sideFun hCc hc hc0 hp hx'C
    obtain ⟨R, Q, z, hRpre, hx'R, hzR, hRnn, hzpos, hzC, hQ⟩ := hbey f' hf'
    -- the wall at `x` is strictly on this side of the wall at `x'`
    have hmiss : ∀ r ∈ R, f r ≠ 0 := by
      intro r hr h0
      have hrW : r ∈ connectedComponentIn (p ⁻¹' C) x := (hf.1 r).1 h0
      have hWmiss : ∀ v ∈ connectedComponentIn (p ⁻¹' C) x, f' v ≠ 0 := fun v hv hv0 =>
        hw ((connectedComponentIn_eq hv).trans (connectedComponentIn_eq ((hf'.1 v).1 hv0)).symm ▸
          mem_connectedComponentIn hx'C)
      have hxnn : 0 ≤ sideSign s * f' x :=
        TwoSidedLift.IsSide.nonneg hc hc0 hp hf' hPpre hPside ⟨1, hL1⟩
          (mem_connectedComponentIn hx'C) ⟨0, hL0⟩
      have hiff := TwoSidedLift.pos_iff_of_isPreconnected (map_continuous f')
        isPreconnected_connectedComponentIn hWmiss (mem_connectedComponentIn hxC) hrW
      have h1 := hRnn r hr
      have h2 := hWmiss x (mem_connectedComponentIn hxC)
      have h3 := hWmiss r hrW
      cases s <;> simp [sideSign] at hxnn h1
      · exact h3 (le_antisymm (not_lt.1 fun hlt => absurd (hiff.2 hlt) (by linarith)) h1)
      · exact h3 (le_antisymm h1 (hiff.1 (lt_of_le_of_ne hxnn h2.symm)).le)
    have hsame : ∀ {r}, r ∈ R → (0 < f x' ↔ 0 < f r) :=
      TwoSidedLift.pos_iff_of_isPreconnected (map_continuous f) hRpre hmiss hx'R
    have hpos' : ∀ r ∈ R, 0 < sideSign s * f r := fun r hr => by
      have h1 := hmiss r hr
      cases s <;> simp [sideSign] at hpos ⊢
      · exact lt_of_le_of_ne (not_lt.1 fun hlt => absurd ((hsame hr).2 hlt) (by linarith)) h1
      · exact (hsame hr).1 hpos
    refine ⟨range L ∪ R, Q, z, hPpre.union x'.1 ⟨1, hL1⟩ hx'R hRpre, Or.inl ⟨0, hL0⟩, Or.inr hzR,
      ?_, hpos' z hzR, hzC, hQ⟩
    rintro r (hr | hr)
    exacts [hnn r hr, (hpos' r hr).le]

variable (c C H p) in
/-- A point reached from the wall at `x` on a piece in half `s = e`, or beyond that wall. -/
def IsPast (x : E) (s e : Bool) (y : E) : Prop :=
  (e = s ∧ ∃ Q : Set E, IsPreconnected Q ∧ x ∈ Q ∧ y ∈ Q ∧ Q ⊆ p ⁻¹' H e) ∨
    IsBeyond C H c p x s e y

omit [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  [LocallyPathConnectedSpace C] in
include hp in
/-- The end of a word that cannot be shortened is past the wall where it starts. -/
theorem isPast_monodromy {n : ℕ} {s e : Bool} {a b : S} {q : Path.Homotopic.Quotient a b}
    (w : Word S C H n s e q) (x : p ⁻¹' {(a : X)})
    (h : n = 0 ∨ IsBeyond C H c p x s e (hp.monodromy (q.map (incl S)) x)) :
    IsPast C H c p x s e (hp.monodromy (q.map (incl S)) x) := by
  rcases h with rfl | h
  · cases w with
    | one δ hδ =>
      let M := hp.liftPath (δ.map (incl S).continuous) x ((Path.source _).trans x.2.symm)
      refine Or.inl ⟨rfl, range M, isPreconnected_range M.continuous, ⟨0, hp.liftPath_zero ..⟩,
        ⟨1, rfl⟩, ?_⟩
      rintro _ ⟨t, rfl⟩
      show p (M t) ∈ H s
      rw [show p (M t) = δ t from congrFun (hp.liftPath_lifts _ _ _) t]
      exact hδ t
  · exact Or.inr h

omit [LocallyPathConnectedSpace C] in
include hCc hc hc0 hside hp in
/-- No point is past both of two walls that are joined in one half. -/
theorem not_isPast_both {s e : Bool} {x x' y : E} (hx : p x ∈ C) (hx' : p x' ∈ C)
    (hw : x' ∉ connectedComponentIn (p ⁻¹' C) x) {P : Set E} (hP : IsPreconnected P)
    (hxP : x ∈ P) (hx'P : x' ∈ P) (hPs : P ⊆ p ⁻¹' H s)
    (h : IsPast C H c p x (!s) e y) (h' : IsPast C H c p x' (!s) e y) : False := by
  obtain ⟨f, hf⟩ := TwoSidedLift.exists_sideFun hCc hc hc0 hp hx
  obtain ⟨f', hf'⟩ := TwoSidedLift.exists_sideFun hCc hc hc0 hp hx'
  have hmx := mem_connectedComponentIn (F := p ⁻¹' C) hx
  have hmx' := mem_connectedComponentIn (F := p ⁻¹' C) hx'
  have hsd : ∀ {u : Bool} {T : Set E}, T ⊆ p ⁻¹' H u → ∀ r ∈ T, p r ∈ range c →
      0 ≤ sideSign u * TwoSidedLift.height c (p r) := fun hT r hr hrc =>
    (hside _ _ hrc).1 (hT hr)
  have hs0 : ∀ u : Bool, sideSign u ≠ 0 := fun u => by cases u <;> simp [sideSign]
  have hpos : 0 < sideSign s * f x' :=
    (TwoSidedLift.IsSide.nonneg hc hc0 hp hf hP (hsd hPs) hxP hmx hx'P).lt_of_ne fun h0 =>
      hw ((hf.1 x').1 ((mul_eq_zero.1 h0.symm).resolve_left (hs0 s)))
  have hmiss : ∀ v ∈ connectedComponentIn (p ⁻¹' C) x, f' v ≠ 0 := fun v hv hv0 =>
    hw ((connectedComponentIn_eq hv).trans (connectedComponentIn_eq ((hf'.1 v).1 hv0)).symm ▸ hmx')
  have hneg : ∀ v ∈ connectedComponentIn (p ⁻¹' C) x, 0 < sideSign s * f' v := fun v hv => by
    have hxnn := (TwoSidedLift.IsSide.nonneg hc hc0 hp hf' hP (hsd hPs) hx'P hmx' hxP).lt_of_ne
      fun h0 => hmiss x hmx ((mul_eq_zero.1 h0.symm).resolve_left (hs0 s))
    exact (TwoSidedLift.pos_iff_of_isPreconnected (f := fun r => sideSign s * f' r) (by fun_prop)
      isPreconnected_connectedComponentIn (fun r hr => mul_ne_zero (hs0 s) (hmiss r hr)) hmx
      hv).1 hxnn
  -- the last piece of each
  obtain ⟨Q, z, hQ, hzQ, hyQ, hQe, hz⟩ : ∃ (Q : Set E) (z : E), IsPreconnected Q ∧ z ∈ Q ∧
      y ∈ Q ∧ Q ⊆ p ⁻¹' H e ∧ ((z = x ∧ e = !s) ∨ 0 < sideSign (!s) * f z) := by
    rcases h with ⟨he, Q, hQ, hxQ, hyQ, hQe⟩ | h
    · exact ⟨Q, x, hQ, hxQ, hyQ, hQe, Or.inl ⟨rfl, he⟩⟩
    · obtain ⟨R, Q, z, -, -, -, -, hzpos, -, hQ, hzQ, hyQ, hQe⟩ := h f hf
      exact ⟨Q, z, hQ, hzQ, hyQ, hQe, Or.inr hzpos⟩
  obtain ⟨Q', z', hQ', hz'Q', hyQ', hQ'e, hz'⟩ : ∃ (Q' : Set E) (z' : E), IsPreconnected Q' ∧
      z' ∈ Q' ∧ y ∈ Q' ∧ Q' ⊆ p ⁻¹' H e ∧ 0 < sideSign s * f z' := by
    rcases h' with ⟨he, Q', hQ', hx'Q', hyQ', hQ'e⟩ | h'
    · exact ⟨Q', x', hQ', hx'Q', hyQ', hQ'e, hpos⟩
    · obtain ⟨R', Q', z', hR', hx'R', hz'R', hR'nn, -, -, hQ', hz'Q', hyQ', hQ'e⟩ := h' f' hf'
      have hRmiss : ∀ r ∈ R', sideSign s * f r ≠ 0 := fun r hr h0 => by
        have h1 := hR'nn r hr
        have h2 := hneg r ((hf.1 r).1 ((mul_eq_zero.1 h0).resolve_left (hs0 s)))
        rw [sideSign_not] at h1
        linarith
      exact ⟨Q', z', hQ', hz'Q', hyQ', hQ'e, (TwoSidedLift.pos_iff_of_isPreconnected
        (f := fun r => sideSign s * f r) (by fun_prop) hR' hRmiss hx'R' hz'R').1 hpos⟩
  have hU := hQ.union y hyQ hyQ' hQ'
  have hUe : Q ∪ Q' ⊆ p ⁻¹' H e := union_subset hQe hQ'e
  by_cases hmeet : ∃ r ∈ Q ∪ Q', r ∈ connectedComponentIn (p ⁻¹' C) x
  · obtain ⟨r, hr, hrx⟩ := hmeet
    have h1 := TwoSidedLift.IsSide.nonneg hc hc0 hp hf hU (hsd hUe) hr hrx (Or.inl hzQ)
    have h2 := TwoSidedLift.IsSide.nonneg hc hc0 hp hf hU (hsd hUe) hr hrx (Or.inr hz'Q')
    rcases hz with ⟨rfl, rfl⟩ | hz
    · rw [sideSign_not] at h2
      linarith
    · rw [sideSign_not] at hz
      cases e <;> cases s <;> simp [sideSign] at h1 h2 hz hz' <;> linarith
  · rcases hz with ⟨rfl, -⟩ | hz
    · exact hmeet ⟨_, Or.inl hzQ, hmx⟩
    · have hne : ∀ r ∈ Q ∪ Q', sideSign s * f r ≠ 0 := fun r hr h0 =>
        hmeet ⟨r, hr, (hf.1 r).1 ((mul_eq_zero.1 h0).resolve_left (hs0 s))⟩
      have := (TwoSidedLift.pos_iff_of_isPreconnected (f := fun r => sideSign s * f r)
        (by fun_prop) hU hne (Or.inr hz'Q') (Or.inl hzQ)).1 hz'
      rw [sideSign_not] at hz
      linarith

include hCc hc hc0 hside hp hrefl hcongr hret in
/-- A word whose image is homotopic to a path in a half is related to a path in that half. -/
theorem exists_rel_mem_half
    (htrans : ∀ {a b : S} {q q' q'' : Path.Homotopic.Quotient a b}, R q q' → R q' q'' → R q q'')
    (hmap : ∀ {a b : S} {q q' : Path.Homotopic.Quotient a b}, R q q' →
      q.map (incl S) = q'.map (incl S))
    (hsurj : Function.Surjective p) {n : ℕ} {s : Bool} {a b : S}
    {q : Path.Homotopic.Quotient a b} (hn : Word S C H n s s q) (β : Path (a : X) b)
    (hβ : ∀ t, β t ∈ H s) (hqβ : q.map (incl S) = mk β) :
    ∃ γ : Path a b, (∀ t, (γ t : X) ∈ H s) ∧ R q (mk γ) := by
  induction n using Nat.strong_induction_on generalizing q with | _ n ih =>
  cases hn with
  | one γ h => exact ⟨γ, h, hrefl _⟩
  | @cons k _ _ _ m _ γ h hm q' w =>
    obtain ⟨e₀, he₀⟩ := hsurj (a : X)
    let x : p ⁻¹' {(m : X)} := hp.monodromy (mk (γ.map (incl S).continuous)) ⟨e₀, he₀⟩
    rcases reduce_or_isBeyond hCc hc hc0 hside hp hrefl hcongr hret w hm x
      with hred | h0 | hbey
    · obtain ⟨j, hj, q₁, hq₁, hjw⟩ := hred a γ (by rwa [Bool.not_not])
      rw [Bool.not_not] at hjw
      obtain ⟨δ, hδ, hδq⟩ := ih j (by omega) hjw ((hmap hq₁).symm.trans hqβ)
      exact ⟨δ, hδ, htrans hq₁ hδq⟩
    · subst h0
      cases s <;> cases w
    · obtain ⟨f, hf⟩ := TwoSidedLift.exists_sideFun hCc hc hc0 hp
        (show p x.1 ∈ C by rw [show p x.1 = m from x.2]; exact hm)
      obtain ⟨-, Q, z, -, -, -, -, hzpos, hzC, hQpre, hzQ, hyQ, hQs⟩ := hbey f hf
      let L := hp.liftPath (γ.map (incl S).continuous) e₀ ((Path.source _).trans he₀.symm)
      let M := hp.liftPath β e₀ (β.source.trans he₀.symm)
      have hM : M 1 = (hp.monodromy (q'.map (incl S)) x : E) := by
        have e1 : hp.monodromy (mk β) ⟨e₀, he₀⟩ = hp.monodromy (q'.map (incl S)) x := by
          rw [← hqβ, map_incl_trans]
          exact (hp.monodromy_trans_apply _ _ _).trans rfl
        exact congrArg Subtype.val e1
      have hL0 : L 0 = e₀ := hp.liftPath_zero ..
      have hM0 : M 0 = e₀ := hp.liftPath_zero ..
      have hLM : IsPreconnected ((range L ∪ range M) ∪ Q) :=
        (((isPreconnected_range L.continuous : IsPreconnected (range L))).union e₀
          (show e₀ ∈ range L from ⟨0, hL0⟩) (show e₀ ∈ range M from ⟨0, hM0⟩)
          (isPreconnected_range M.continuous)).union (M 1) (Or.inr ⟨1, rfl⟩) (hM ▸ hyQ) hQpre
      have hsd : ∀ r ∈ (range L ∪ range M) ∪ Q, p r ∈ range c →
          0 ≤ sideSign s * TwoSidedLift.height c (p r) := by
        rintro r ((⟨t, rfl⟩ | ⟨t, rfl⟩) | hr) hrc
        · refine (hside s _ hrc).1 ?_
          rw [show p (L t) = γ t from congrFun (hp.liftPath_lifts _ _ _) t]
          exact h t
        · refine (hside s _ hrc).1 ?_
          rw [show p (M t) = β t from congrFun (hp.liftPath_lifts _ _ _) t]
          exact hβ t
        · exact (hside s _ hrc).1 (hQs hr)
      have := TwoSidedLift.IsSide.nonneg hc hc0 hp hf hLM hsd
        (show (x : E) ∈ (range L ∪ range M) ∪ Q from Or.inl (Or.inl ⟨1, rfl⟩))
        (mem_connectedComponentIn (show p x.1 ∈ C by rw [show p x.1 = m from x.2]; exact hm))
        (Or.inr hzQ)
      rw [sideSign_not] at hzpos
      linarith

omit R in
include hcl hH hHC he heC heH hCc hc hc0 hside hp in
/-- A path in the set that is homotopic in the space to a path in a half is homotopic in the set
to a path in that half. -/
theorem exists_path_homotopic
    (hret : ∀ (s : Bool) (a b : S), (a : X) ∈ C → (b : X) ∈ C → ∀ α : Path a b,
      (∀ t, (α t : X) ∈ H s) → ∀ β : Path (a : X) b, (∀ t, β t ∈ C) →
      (α.map continuous_subtype_val).Homotopic β →
      ∃ η : Path a b, (∀ t, (η t : X) ∈ C) ∧ α.Homotopic η)
    (hsurj : Function.Surjective p) {s : Bool} {a b : S} (α : Path a b)
    (β : Path (a : X) b) (hβ : ∀ t, β t ∈ H s)
    (hαβ : (α.map continuous_subtype_val).Homotopic β) :
    ∃ γ : Path a b, (∀ t, (γ t : X) ∈ H s) ∧ α.Homotopic γ := by
  obtain ⟨n, hn⟩ :=
    exists_word hcl hH hHC hCc.isClosed he heC heH α s s (β.source ▸ hβ 0) (β.target ▸ hβ 1)
  obtain ⟨γ, hγ, h⟩ := exists_rel_mem_half hCc hc hc0 hside hp
    (R := fun {_ _} => Eq) (fun _ => rfl) (fun h h' => h ▸ h' ▸ rfl)
    (fun s a b ha hb α hα β' hβ' h => (hret s a b ha hb α hα β' hβ' h).imp fun _ h =>
      ⟨h.1, Path.Homotopic.Quotient.eq.2 h.2⟩)
    (fun h h' => h.trans h') (fun h => h ▸ rfl) hsurj hn β hβ
    (Path.Homotopic.Quotient.eq.2 hαβ)
  exact ⟨γ, hγ, Path.Homotopic.Quotient.eq.1 h⟩

end Covering

end Decomposition

end Canon.SeamPaths

end
