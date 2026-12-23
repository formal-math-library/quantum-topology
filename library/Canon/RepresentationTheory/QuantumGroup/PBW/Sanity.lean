import Canon.RepresentationTheory.QuantumGroup.PBW
import Canon.Lemmas.RootSystem.GL3Weyl
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.RootSystem.ReducedWord
import Mathlib.Tactic

/-!
# Tests for the convex ordering of positive roots and for reduced words of the longest element

For a word `w = (i₁, …, i_t)` in the indices of the roots of a root pairing,
`RootPairing.convexOrderingRoot P w r` is the root `s_{i₁} ⋯ s_{i_{r-1}} (α_{i_r})`.

* For every root pairing: the first root is `α_{i₁}`, the list of a word `i :: w` is that of `w`
  moved by `s_i`, every member of the list is a root, the second root is
  `α_{i₂} - ⟨α_{i₂}, α_{i₁}^∨⟩ α_{i₁}`, and a repeated letter gives the negative root `-α_i`.
* The roots of a word agree with `QuantumGroup.CartanDatum.wordRoot`, the same roots computed in
  the root lattice of a Cartan datum (`ofRootLattice_wordRoot`).
* For a reduced crystallographic root pairing with a base, and a reduced word `w` of the longest
  element: `r ↦ γ_r(w)` is a bijection from the places of `w` onto the positive roots
  (`bijOn_convexOrderingRoot`), so each positive root has exactly one place, and if
  `γ_c = γ_a + γ_d` with `a < d` then `a < c < d` (`convexOrderingRoot_between`): the convexity
  property, proved for every word in the simple reflections whose roots are distinct and positive.
* A word of the longest element in the simple reflections lists every positive root and so has
  at least as many letters as there are positive roots; a word with more letters than that has
  two equal or opposite roots, and removing two letters gives a shorter word with the same
  product.  Hence `RootPairing.Base.IsReducedWordOfLongest w` holds exactly when `w` is a word of
  the longest element in the simple reflections and no word in the simple reflections with the
  same product is shorter (`isReducedWordOfLongest_iff_forall_length_le`).
* In the root datum of `GL₃` (type `A₂`, simple roots `α = e₁ - e₂`, `β = e₂ - e₃`): the two
  reduced words of the longest element list the positive roots as `α, α + β, β` and as
  `β, α + β, α`; these lists are exactly the positive roots; `α + β` stands between `α` and `β`;
  the word `s_α s_α s_β` lists a negative root.
* `RootPairing.Base.IsReducedWordOfLongest` holds for these two words and fails for
  `s_α s_α s_α` (not the longest element), for `s_{α+β} s_{α+β} s_{α+β}` (letters not simple),
  for `s_α s_β` (too short) and for `s_α s_β s_α s_α s_α` (a word of the longest element that is
  not reduced).
-/

namespace RootPairing.ConvexOrderingSanity

open RootPairing RootPairingExamples QuantumGroup

section General

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The first root of the list of a word is the root of its first letter. -/
theorem convexOrderingRoot_cons_zero (i : ι) (w : List ι) :
    P.convexOrderingRoot (i :: w) ⟨0, Nat.succ_pos _⟩ = P.root i := by
  simp [convexOrderingRoot]

/-- The list of roots of the word `i :: w`, after its first member, is the list of `w` moved by
the reflection `s_i`. -/
theorem convexOrderingRoot_cons_succ (i : ι) (w : List ι) (r : Fin w.length) :
    P.convexOrderingRoot (i :: w) r.succ = P.reflection i (P.convexOrderingRoot w r) := by
  simp [convexOrderingRoot]

/-- Every member of the list of a word is a root. -/
theorem exists_root_eq_convexOrderingRoot (w : List ι) (r : Fin w.length) :
    ∃ k, P.convexOrderingRoot w r = P.root k := by
  induction w with
  | nil => exact r.elim0
  | cons i w ih =>
    refine Fin.cases ?_ (fun r => ?_) r
    · exact ⟨i, convexOrderingRoot_cons_zero P i w⟩
    · obtain ⟨k, hk⟩ := ih r
      exact ⟨P.reflectionPerm i k, by
        rw [convexOrderingRoot_cons_succ, hk, root_reflectionPerm]⟩

/-- The second root of the list is `s_i (α_j) = α_j - ⟨α_j, α_i^∨⟩ α_i`. -/
theorem convexOrderingRoot_pair (i j : ι) :
    P.convexOrderingRoot [i, j] ⟨1, Nat.one_lt_two⟩ = P.root j - P.pairing j i • P.root i := by
  simp [convexOrderingRoot, reflection_apply]

/-- A repeated letter gives a negative root: the second root of the word `(i, i)` is `-α_i`. -/
theorem convexOrderingRoot_self (i : ι) :
    P.convexOrderingRoot [i, i] ⟨1, Nat.one_lt_two⟩ = -P.root i := by
  simp [convexOrderingRoot]

/-- The additive map from the root lattice of a Cartan datum on `I` to the weight space of a root
pairing that sends the `i`-th simple root to the root of index `e i`. -/
noncomputable def ofRootLattice {I : Type*} (e : I → ι) : (I →₀ ℤ) →+ M :=
  Finsupp.liftAddHom fun i => zmultiplesHom M (P.root (e i))

/-- The map `ofRootLattice` sends `n` times the `i`-th simple root to `n` times the root of
index `e i`. -/
theorem ofRootLattice_single {I : Type*} (e : I → ι) (i : I) (n : ℤ) :
    ofRootLattice P e (Finsupp.single i n) = n • P.root (e i) := by
  simp [ofRootLattice]

/-- The map `ofRootLattice` carries the simple reflections of the root lattice of a Cartan datum
to the reflections of a root pairing whose simple roots have that Cartan matrix. -/
theorem ofRootLattice_rootLatticeReflection {I : Type*} (C : CartanDatum I) (e : I → ι)
    (h : ∀ i j, P.pairing (e j) (e i) = (C.cartan i j : R)) (i : I) (μ : I →₀ ℤ) :
    ofRootLattice P e (C.rootLatticeReflection i μ) = P.reflection (e i) (ofRootLattice P e μ) := by
  have key : (ofRootLattice P e).comp (C.rootLatticeReflection i) =
      ((P.reflection (e i)).toLinearMap.toAddMonoidHom).comp (ofRootLattice P e) := by
    refine Finsupp.addHom_ext fun j n => ?_
    simp only [AddMonoidHom.comp_apply, CartanDatum.rootLatticeReflection, AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply, map_sub, ofRootLattice_single, Finsupp.singleAddHom_apply,
      CartanDatum.simpleCoroot, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, map_zsmul, reflection_apply_root, h,
      Int.cast_smul_eq_zsmul, smul_sub, smul_eq_mul, mul_smul]
  exact DFunLike.congr_fun key μ

/-- The map `ofRootLattice` carries the product of the simple reflections of a word to the
product of the reflections of the root pairing. -/
theorem ofRootLattice_wordProd {I : Type*} (C : CartanDatum I) (e : I → ι)
    (h : ∀ i j, P.pairing (e j) (e i) = (C.cartan i j : R)) (w : List I) (μ : I →₀ ℤ) :
    ofRootLattice P e (C.wordProd w μ) =
      ((w.map e).map P.reflection).prod (ofRootLattice P e μ) := by
  induction w with
  | nil => simp [CartanDatum.wordProd]
  | cons i w ih =>
    have e1 : C.wordProd (i :: w) μ = C.rootLatticeReflection i (C.wordProd w μ) := rfl
    rw [e1, ofRootLattice_rootLatticeReflection P C e h, ih]
    simp

/-- The two parts of the library agree: the roots `γ_r` of a word computed in the root lattice of a Cartan
datum go to the roots of the convex ordering of any root pairing whose simple roots have that
Cartan matrix. -/
theorem ofRootLattice_wordRoot {I : Type*} (C : CartanDatum I) (e : I → ι)
    (h : ∀ i j, P.pairing (e j) (e i) = (C.cartan i j : R)) (w : List I) (r : Fin w.length) :
    ofRootLattice P e (C.wordRoot w r) =
      P.convexOrderingRoot (w.map e) (r.cast (List.length_map e).symm) := by
  rw [CartanDatum.wordRoot, ofRootLattice_wordProd P C e h, ofRootLattice_single, one_smul]
  simp [convexOrderingRoot, List.map_take]

/-- The inverse of the product of the reflections of a word acts by applying the reflections one
after the other, the first letter first. -/
theorem inv_prod_smul (l : List ι) (x : M) :
    (l.map (weylGroup.ofIdx P)).prod⁻¹ • x = l.foldl (fun y j => P.reflection j y) x := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_inv_rev, mul_smul, List.foldl_cons, ← ih]
    congr 1
    rw [inv_smul_eq_iff]
    simp

/-- Two elements of the Weyl group that act in the same way on the weight space are equal. -/
theorem weylGroup_ext {g h : P.weylGroup} (hgh : ∀ x : M, g • x = h • x) : g = h := by
  refine Subtype.ext (Equiv.weightHom_injective P ?_)
  ext x
  exact hgh x

/-- The reflection in the root `s_c (α_i)` is the conjugate `s_c s_i s_c`. -/
theorem ofIdx_reflectionPerm (c i : ι) :
    weylGroup.ofIdx P (P.reflectionPerm c i) =
      weylGroup.ofIdx P c * weylGroup.ofIdx P i * weylGroup.ofIdx P c := by
  refine weylGroup_ext P fun x => ?_
  simp [mul_smul, reflection_reflectionPerm]

/-- A reflection is an involution. -/
theorem ofIdx_mul_self (i : ι) : weylGroup.ofIdx P i * weylGroup.ofIdx P i = 1 := by
  refine weylGroup_ext P fun x => ?_
  simp [mul_smul]

/-- The roots `α_i` and `-α_i` have the same reflection. -/
theorem ofIdx_eq_of_root_eq {c i : ι} (h : P.root c = P.root i ∨ P.root c = -P.root i) :
    weylGroup.ofIdx P c = weylGroup.ofIdx P i := by
  rcases h with h | h
  · rw [P.root.injective h]
  · have h1 : c = P.reflectionPerm i i := P.root.injective (by simp [h])
    rw [h1, ofIdx_reflectionPerm, ofIdx_mul_self, one_mul]

/-- **Deletion of a letter.**  If the root `γ_k(l)` of a word `l` is `α_i` or `-α_i`, then
`s_i` times the product of `l` is the product of a word got from `l` by removing one letter. -/
theorem exists_sublist_prod_eq_ofIdx_mul (l : List ι) (i : ι) (k : Fin l.length)
    (h : P.convexOrderingRoot l k = P.root i ∨ P.convexOrderingRoot l k = -P.root i) :
    ∃ l' : List ι, l'.Sublist l ∧ l'.length + 1 = l.length ∧
      (l'.map (weylGroup.ofIdx P)).prod =
        weylGroup.ofIdx P i * (l.map (weylGroup.ofIdx P)).prod := by
  induction l generalizing i with
  | nil => exact k.elim0
  | cons c l ih =>
    cases k using Fin.cases with
    | zero =>
      have h0 : P.convexOrderingRoot (c :: l) 0 = P.root c := convexOrderingRoot_cons_zero P c l
      rw [h0] at h
      refine ⟨l, List.sublist_cons_self c l, rfl, ?_⟩
      rw [List.map_cons, List.prod_cons, ofIdx_eq_of_root_eq P h, ← mul_assoc, ofIdx_mul_self,
        one_mul]
    | succ k =>
      rw [convexOrderingRoot_cons_succ] at h
      have h' : P.convexOrderingRoot l k = P.root (P.reflectionPerm c i) ∨
          P.convexOrderingRoot l k = -P.root (P.reflectionPerm c i) := by
        rw [root_reflectionPerm]
        rcases h with h | h
        · exact Or.inl (by rw [← h, P.reflection_same])
        · exact Or.inr (by rw [← map_neg, ← h, P.reflection_same])
      obtain ⟨l', hsub, hlen, hprod⟩ := ih (P.reflectionPerm c i) k h'
      refine ⟨c :: l', hsub.cons_cons c, by simp [hlen], ?_⟩
      rw [List.map_cons, List.prod_cons, hprod, ofIdx_reflectionPerm, List.map_cons,
        List.prod_cons]
      simp only [← mul_assoc]
      rw [ofIdx_mul_self, one_mul]

/-- **Deletion of two letters.**  If two of the roots of a word `l` are equal or opposite, then
a word got from `l` by removing letters has the same product and fewer letters. -/
theorem exists_sublist_prod_eq (l : List ι) {j k : Fin l.length} (hjk : j < k)
    (h : P.convexOrderingRoot l k = P.convexOrderingRoot l j ∨
      P.convexOrderingRoot l k = -P.convexOrderingRoot l j) :
    ∃ l' : List ι, l'.Sublist l ∧ l'.length < l.length ∧
      (l'.map (weylGroup.ofIdx P)).prod = (l.map (weylGroup.ofIdx P)).prod := by
  induction l with
  | nil => exact k.elim0
  | cons i l ih =>
    cases k using Fin.cases with
    | zero => exact absurd hjk (Fin.not_lt_zero j)
    | succ k =>
      cases j using Fin.cases with
      | zero =>
        have h0 : P.convexOrderingRoot (i :: l) 0 = P.root i := convexOrderingRoot_cons_zero P i l
        rw [h0, convexOrderingRoot_cons_succ] at h
        have h' : P.convexOrderingRoot l k = P.root i ∨ P.convexOrderingRoot l k = -P.root i := by
          rcases h with h | h
          · exact Or.inr (by rw [← P.reflection_apply_self, ← h, P.reflection_same])
          · refine Or.inl ?_
            have h2 := congrArg (P.reflection i) h
            rwa [P.reflection_same, map_neg, P.reflection_apply_self, neg_neg] at h2
        obtain ⟨l', hsub, hlen, hprod⟩ := exists_sublist_prod_eq_ofIdx_mul P l i k h'
        exact ⟨l', hsub.cons i, by simp [← hlen], by rw [hprod, List.map_cons, List.prod_cons]⟩
      | succ j =>
        rw [convexOrderingRoot_cons_succ, convexOrderingRoot_cons_succ] at h
        have h' : P.convexOrderingRoot l k = P.convexOrderingRoot l j ∨
            P.convexOrderingRoot l k = -P.convexOrderingRoot l j := by
          rcases h with h | h
          · exact Or.inl ((P.reflection i).injective h)
          · exact Or.inr ((P.reflection i).injective (by rw [h, map_neg]))
        obtain ⟨l', hsub, hlen, hprod⟩ := ih (Fin.succ_lt_succ_iff.1 hjk) h'
        exact ⟨i :: l', hsub.cons_cons i, by simpa using hlen, by
          rw [List.map_cons, List.prod_cons, hprod, List.map_cons, List.prod_cons]⟩

end General

section ReducedWords

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- A simple root is a positive root. -/
theorem root_mem_posRoots {i : ι} (hi : i ∈ b.support) : P.root i ∈ P.root '' {j | b.IsPos j} :=
  ⟨i, show 0 < b.height i by rw [Base.height_one_of_mem_support hi]; norm_num, rfl⟩

/-- A simple root is not the sum of two positive roots. -/
theorem root_ne_add_of_mem_posRoots {i : ι} (hi : i ∈ b.support) {x y : M}
    (hx : x ∈ P.root '' {j | b.IsPos j}) (hy : y ∈ P.root '' {j | b.IsPos j}) :
    P.root i ≠ x + y := by
  obtain ⟨j, hj, rfl⟩ := hx
  obtain ⟨k, hk, rfl⟩ := hy
  intro h
  have h1 := b.height_add h
  rw [Base.height_one_of_mem_support hi] at h1
  have hj' : 0 < b.height j := hj
  have hk' : 0 < b.height k := hk
  omega

/-- The negative of a positive root is not a positive root. -/
theorem neg_notMem_posRoots {x : M} (hx : x ∈ P.root '' {j | b.IsPos j}) :
    -x ∉ P.root '' {j | b.IsPos j} := by
  obtain ⟨j, hj, rfl⟩ := hx
  rintro ⟨k, hk, hkj⟩
  have h1 : k = P.reflectionPerm j j := P.root.injective (by simp [hkj])
  subst h1
  exact (Base.IsPos.neg_iff_not b j).1 hk hj

/-- The element of the Weyl group that sends every positive root to a negative one sends, as
does its inverse, no positive root to a positive root. -/
theorem inv_smul_notMem_posRoots {g : P.weylGroup} (hg : b.IsLongestElement g) {x : M}
    (hx : x ∈ P.root '' {j | b.IsPos j}) : g⁻¹ • x ∉ P.root '' {j | b.IsPos j} := by
  obtain ⟨i, hi, rfl⟩ := hx
  rintro ⟨k, hk, hki⟩
  rw [P.weylGroup_apply_root] at hki
  have h1 : P.weylGroupToPerm g k = i := by
    rw [P.root.injective hki, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply]
  exact hg k hk (h1 ▸ hi)

variable [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- A simple reflection `s_i` permutes the positive roots other than `α_i`. -/
theorem reflection_mem_posRoots {i : ι} (hi : i ∈ b.support) {x : M}
    (hx : x ∈ P.root '' {j | b.IsPos j}) (hne : x ≠ P.root i) :
    P.reflection i x ∈ P.root '' {j | b.IsPos j} := by
  obtain ⟨j, hj, rfl⟩ := hx
  exact ⟨P.reflectionPerm i j, Base.IsPos.reflectionPerm hj hi fun h => hne (h ▸ rfl),
    P.root_reflectionPerm i j⟩

/-- **Sign change.**  Let `l` be a word in the simple reflections and `x` a positive root.  If
applying the reflections of `l` to `x` one after the other, the first letter first, ends
outside the positive roots, then `x` is one of the roots `γ_k` of the word `l`. -/
theorem exists_eq_convexOrderingRoot_of_foldl_notMem (l : List ι) (hl : ∀ j ∈ l, j ∈ b.support)
    {x : M} (hx : x ∈ P.root '' {j | b.IsPos j})
    (h : l.foldl (fun y j => P.reflection j y) x ∉ P.root '' {j | b.IsPos j}) :
    ∃ k, x = P.convexOrderingRoot l k := by
  induction l generalizing x with
  | nil => exact absurd hx h
  | cons i l ih =>
    by_cases hxi : x = P.root i
    · exact ⟨⟨0, Nat.succ_pos _⟩, by rw [convexOrderingRoot_cons_zero, hxi]⟩
    · obtain ⟨k, hk⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
        (reflection_mem_posRoots b (hl i List.mem_cons_self) hx hxi) h
      exact ⟨k.succ, by rw [convexOrderingRoot_cons_succ, ← hk, P.reflection_same]⟩

/-- **Every positive root occurs among the roots of a word of the longest element.**  If the
product of the simple reflections of the word `l` is the longest element, then each positive
root is `γ_k(l)` for some place `k`. -/
theorem exists_convexOrderingRoot_eq_root {l : List ι} (hl : ∀ j ∈ l, j ∈ b.support)
    (hlong : b.IsLongestElement (l.map (weylGroup.ofIdx P)).prod) {i : ι} (hi : b.IsPos i) :
    ∃ k, P.convexOrderingRoot l k = P.root i := by
  obtain ⟨k, hk⟩ := exists_eq_convexOrderingRoot_of_foldl_notMem b l hl ⟨i, hi, rfl⟩
    (inv_prod_smul P l _ ▸ inv_smul_notMem_posRoots b hlong ⟨i, hi, rfl⟩)
  exact ⟨k, hk.symm⟩

/-- **A word of the longest element has at least as many letters as there are positive
roots.** -/
theorem card_isPos_le_length {l : List ι} (hl : ∀ j ∈ l, j ∈ b.support)
    (hlong : b.IsLongestElement (l.map (weylGroup.ofIdx P)).prod) :
    Nat.card {i // b.IsPos i} ≤ l.length := by
  choose G hG using fun i : {i // b.IsPos i} => exists_convexOrderingRoot_eq_root b hl hlong i.2
  have hGinj : Function.Injective G := fun i i' h =>
    Subtype.ext (P.root.injective (by rw [← hG i, ← hG i', h]))
  simpa using Nat.card_le_card_of_injective G hGinj

/-- **A reduced word of the longest element is a shortest one**: a word in the simple
reflections with the same product has at least as many letters. -/
theorem length_le_of_isReducedWordOfLongest {w l : List ι} (hw : b.IsReducedWordOfLongest w)
    (hl : ∀ j ∈ l, j ∈ b.support)
    (h : (l.map (weylGroup.ofIdx P)).prod = (w.map (weylGroup.ofIdx P)).prod) :
    w.length ≤ l.length :=
  hw.2.2.trans_le (card_isPos_le_length b hl (h ▸ hw.2.1))

/-- **The roots of a reduced word of the longest element are exactly the positive roots, each
listed once.**  For a reduced word `w` of the longest element, `r ↦ γ_r(w)` is a bijection from
the places of `w` onto the set of the positive roots. -/
theorem bijOn_convexOrderingRoot {w : List ι} (hw : b.IsReducedWordOfLongest w) :
    Set.BijOn (P.convexOrderingRoot w) Set.univ (P.root '' {j | b.IsPos j}) := by
  obtain ⟨hs, hlong, hcard⟩ := hw
  choose G hG using fun i : {i // b.IsPos i} => exists_convexOrderingRoot_eq_root b hs hlong i.2
  have hGinj : Function.Injective G := fun i i' h =>
    Subtype.ext (P.root.injective (by rw [← hG i, ← hG i', h]))
  have hGbij : Function.Bijective G :=
    hGinj.bijective_of_nat_card_le (by rw [Nat.card_fin, hcard])
  refine ⟨fun k _ => ?_, fun k _ k' _ h => ?_, fun x hx => ?_⟩
  · obtain ⟨i, rfl⟩ := hGbij.2 k
    exact ⟨i, i.2, (hG i).symm⟩
  · obtain ⟨i, rfl⟩ := hGbij.2 k
    obtain ⟨i', rfl⟩ := hGbij.2 k'
    rw [hG i, hG i'] at h
    rw [Subtype.ext (P.root.injective h)]
  · obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨G ⟨i, hi⟩, Set.mem_univ _, hG ⟨i, hi⟩⟩

/-- **Each positive root has exactly one place in the convex ordering** of a reduced word of the
longest element. -/
theorem existsUnique_convexOrderingRoot_eq {w : List ι} (hw : b.IsReducedWordOfLongest w) {i : ι}
    (hi : b.IsPos i) : ∃! r, P.convexOrderingRoot w r = P.root i := by
  have hbij := bijOn_convexOrderingRoot b hw
  obtain ⟨r, -, hr⟩ := hbij.2.2 ⟨i, hi, rfl⟩
  exact ⟨r, hr, fun r' hr' => hbij.2.1 (Set.mem_univ r') (Set.mem_univ r) (hr'.trans hr.symm)⟩

/-- If the roots of the word `i :: l` are distinct positive roots, so are those of `l`. -/
theorem convexOrderingRoot_tail {i : ι} {l : List ι} (hi : i ∈ b.support)
    (hpos : ∀ r, P.convexOrderingRoot (i :: l) r ∈ P.root '' {j | b.IsPos j})
    (hinj : Function.Injective (P.convexOrderingRoot (i :: l))) :
    (∀ r, P.convexOrderingRoot l r ∈ P.root '' {j | b.IsPos j}) ∧
      Function.Injective (P.convexOrderingRoot l) := by
  refine ⟨fun r => ?_, fun r r' h => ?_⟩
  · have h1 := reflection_mem_posRoots b hi (hpos r.succ) fun h =>
      Fin.succ_ne_zero r (hinj (h.trans (convexOrderingRoot_cons_zero P i l).symm))
    rwa [convexOrderingRoot_cons_succ, P.reflection_same] at h1
  · exact Fin.succ_injective _ (hinj (by
      rw [convexOrderingRoot_cons_succ, convexOrderingRoot_cons_succ, h]))

/-- Let the roots `γ_r` of a word `l` in the simple reflections be distinct positive roots, and
let `β` be a positive root that is none of them.  If `γ_d = β + γ_c`, then `γ_c` comes before
`γ_d`. -/
theorem lt_of_convexOrderingRoot_eq_add (l : List ι) (hl : ∀ j ∈ l, j ∈ b.support)
    (hpos : ∀ r, P.convexOrderingRoot l r ∈ P.root '' {j | b.IsPos j})
    (hinj : Function.Injective (P.convexOrderingRoot l)) {β : M}
    (hβ : β ∈ P.root '' {j | b.IsPos j}) (hβl : β ∉ Set.range (P.convexOrderingRoot l))
    {c d : Fin l.length} (h : P.convexOrderingRoot l d = β + P.convexOrderingRoot l c) :
    c < d := by
  induction l generalizing β with
  | nil => exact c.elim0
  | cons i l ih =>
    have hi := hl i List.mem_cons_self
    obtain ⟨hpos', hinj'⟩ := convexOrderingRoot_tail b hi hpos hinj
    cases d using Fin.cases with
    | zero =>
      exact absurd ((convexOrderingRoot_cons_zero P i l).symm.trans h)
        (root_ne_add_of_mem_posRoots b hi hβ (hpos c))
    | succ d =>
      cases c using Fin.cases with
      | zero => exact Fin.succ_pos d
      | succ c =>
        rw [convexOrderingRoot_cons_succ, convexOrderingRoot_cons_succ] at h
        have h' : P.convexOrderingRoot l d = P.reflection i β + P.convexOrderingRoot l c := by
          have h2 := congrArg (P.reflection i) h
          rwa [P.reflection_same, map_add, P.reflection_same] at h2
        refine Fin.succ_lt_succ_iff.2 (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hpos'
          hinj' (reflection_mem_posRoots b hi hβ fun hβi =>
            hβl ⟨⟨0, Nat.succ_pos _⟩, by rw [convexOrderingRoot_cons_zero, hβi]⟩) ?_ h')
        rintro ⟨r, hr⟩
        exact hβl ⟨r.succ, by rw [convexOrderingRoot_cons_succ, hr, P.reflection_same]⟩

/-- **Convexity for any word whose roots are distinct positive roots.**  If `γ_c = γ_a + γ_d`
with `γ_a` before `γ_d`, then `γ_c` stands strictly between them. -/
theorem convexOrderingRoot_between_of_injective (l : List ι) (hl : ∀ j ∈ l, j ∈ b.support)
    (hpos : ∀ r, P.convexOrderingRoot l r ∈ P.root '' {j | b.IsPos j})
    (hinj : Function.Injective (P.convexOrderingRoot l)) {a c d : Fin l.length}
    (h : P.convexOrderingRoot l c = P.convexOrderingRoot l a + P.convexOrderingRoot l d)
    (had : a < d) : a < c ∧ c < d := by
  induction l with
  | nil => exact a.elim0
  | cons i l ih =>
    have hi := hl i List.mem_cons_self
    have hl' : ∀ j ∈ l, j ∈ b.support := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    obtain ⟨hpos', hinj'⟩ := convexOrderingRoot_tail b hi hpos hinj
    cases c using Fin.cases with
    | zero =>
      exact absurd ((convexOrderingRoot_cons_zero P i l).symm.trans h)
        (root_ne_add_of_mem_posRoots b hi (hpos a) (hpos d))
    | succ c =>
      cases d using Fin.cases with
      | zero => exact absurd had (Fin.not_lt_zero a)
      | succ d =>
        cases a using Fin.cases with
        | zero =>
          have h0 := h
          rw [convexOrderingRoot_cons_succ, convexOrderingRoot_cons_succ] at h0
          have h1 : P.convexOrderingRoot (i :: l) 0 = P.root i := convexOrderingRoot_cons_zero P i l
          rw [h1] at h0
          have h' : P.convexOrderingRoot l d = P.root i + P.convexOrderingRoot l c := by
            have h2 := congrArg (P.reflection i) h0
            rw [P.reflection_same, map_add, P.reflection_same, P.reflection_apply_self] at h2
            rw [h2]
            abel
          have hil : P.root i ∉ Set.range (P.convexOrderingRoot l) := by
            rintro ⟨r, hr⟩
            have h3 := hpos r.succ
            rw [convexOrderingRoot_cons_succ, hr, P.reflection_apply_self] at h3
            exact neg_notMem_posRoots b (root_mem_posRoots b hi) h3
          exact ⟨Fin.succ_pos c, Fin.succ_lt_succ_iff.2 (lt_of_convexOrderingRoot_eq_add b l hl'
            hpos' hinj' (root_mem_posRoots b hi) hil h')⟩
        | succ a =>
          rw [convexOrderingRoot_cons_succ, convexOrderingRoot_cons_succ,
            convexOrderingRoot_cons_succ] at h
          have h' : P.convexOrderingRoot l c =
              P.convexOrderingRoot l a + P.convexOrderingRoot l d := by
            have h2 := congrArg (P.reflection i) h
            rwa [P.reflection_same, map_add, P.reflection_same, P.reflection_same] at h2
          obtain ⟨h1, h2⟩ := ih hl' hpos' hinj' h' (Fin.succ_lt_succ_iff.1 had)
          exact ⟨Fin.succ_lt_succ_iff.2 h1, Fin.succ_lt_succ_iff.2 h2⟩

/-- **The convexity property.**  Let `w` be a reduced word of the longest element.  If the sum
of the positive roots `γ_a(w)` and `γ_d(w)`, with `a < d`, is the root `γ_c(w)`, then
`a < c < d`: the sum of two positive roots stands between them in the convex ordering. -/
theorem convexOrderingRoot_between {w : List ι} (hw : b.IsReducedWordOfLongest w)
    {a c d : Fin w.length}
    (h : P.convexOrderingRoot w c = P.convexOrderingRoot w a + P.convexOrderingRoot w d)
    (had : a < d) : a < c ∧ c < d :=
  have hbij := bijOn_convexOrderingRoot b hw
  convexOrderingRoot_between_of_injective b w hw.1 (fun r => hbij.1 (Set.mem_univ r))
    (fun r r' hr => hbij.2.1 (Set.mem_univ r) (Set.mem_univ r') hr) h had

end ReducedWords

section ShortestWords

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] (b : P.Base)

/-- A word with more letters than there are positive roots has two roots that are equal or
opposite. -/
theorem exists_lt_convexOrderingRoot_eq_or_neg {l : List ι}
    (hcard : Nat.card {i // b.IsPos i} < l.length) :
    ∃ j k : Fin l.length, j < k ∧ (P.convexOrderingRoot l k = P.convexOrderingRoot l j ∨
      P.convexOrderingRoot l k = -P.convexOrderingRoot l j) := by
  have hf : ∀ r : Fin l.length, ∃ p : {i // b.IsPos i},
      P.convexOrderingRoot l r = P.root p ∨ P.convexOrderingRoot l r = -P.root p := fun r => by
    obtain ⟨k, hk⟩ := exists_root_eq_convexOrderingRoot P l r
    rcases Base.IsPos.or_neg b k with h | h
    · exact ⟨⟨k, h⟩, Or.inl hk⟩
    · exact ⟨⟨_, h⟩, Or.inr (by simp [hk])⟩
  choose f hf using hf
  have hninj : ¬ Function.Injective f := fun hinj =>
    absurd (Nat.card_le_card_of_injective f hinj) (by simpa using hcard)
  obtain ⟨j, k, hfjk, hjk⟩ := Function.not_injective_iff.1 hninj
  have key : ∀ j k : Fin l.length, f j = f k →
      P.convexOrderingRoot l k = P.convexOrderingRoot l j ∨
        P.convexOrderingRoot l k = -P.convexOrderingRoot l j := fun j k h => by
    rcases hf j with h1 | h1 <;> rcases hf k with h2 | h2 <;> rw [h1, h2, h] <;> simp
  rcases lt_or_gt_of_ne hjk with h | h
  · exact ⟨j, k, h, key j k hfjk⟩
  · exact ⟨k, j, h, key k j hfjk.symm⟩

/-- **A word with more letters than there are positive roots is not a shortest one**: a word in
the same letters with the same product has fewer letters. -/
theorem exists_shorter_word {l : List ι} (hl : ∀ j ∈ l, j ∈ b.support)
    (hcard : Nat.card {i // b.IsPos i} < l.length) :
    ∃ l' : List ι, (∀ j ∈ l', j ∈ b.support) ∧ l'.length < l.length ∧
      (l'.map (weylGroup.ofIdx P)).prod = (l.map (weylGroup.ofIdx P)).prod := by
  obtain ⟨j, k, hjk, h⟩ := exists_lt_convexOrderingRoot_eq_or_neg b hcard
  obtain ⟨l', hsub, hlen, hprod⟩ := exists_sublist_prod_eq P l hjk h
  exact ⟨l', fun j hj => hl j (hsub.subset hj), hlen, hprod⟩

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **The reduced words of the longest element are the shortest ones.**  A word `w` satisfies
`RootPairing.Base.IsReducedWordOfLongest` exactly when its letters are simple reflections, its
product is the longest element, and no word in the simple reflections with the same product
has fewer letters. -/
theorem isReducedWordOfLongest_iff_forall_length_le (w : List ι) :
    b.IsReducedWordOfLongest w ↔ (∀ j ∈ w, j ∈ b.support) ∧
      b.IsLongestElement (w.map (weylGroup.ofIdx P)).prod ∧
        ∀ l : List ι, (∀ j ∈ l, j ∈ b.support) →
          (l.map (weylGroup.ofIdx P)).prod = (w.map (weylGroup.ofIdx P)).prod →
            w.length ≤ l.length := by
  refine ⟨fun hw => ⟨hw.1, hw.2.1, fun l hl h => length_le_of_isReducedWordOfLongest b hw hl h⟩,
    fun ⟨hs, hlong, hmin⟩ => ⟨hs, hlong, le_antisymm ?_ (card_isPos_le_length b hs hlong)⟩⟩
  by_contra hlt
  obtain ⟨l', hl', hlen, hprod⟩ := exists_shorter_word b hs (not_le.1 hlt)
  exact absurd (hmin l' hl' hprod) (not_le.2 hlen)

end ShortestWords

section GL3

attribute [local instance] gl3_isReduced

/-- In type `A₂` the reduced word `s_α s_β s_α` of the longest element lists the positive roots
in the order `α`, `α + β`, `β`. -/
theorem gl3_convexOrderingRoot_aba :
    gl3.convexOrderingRoot [0, 1, 0] ⟨0, by decide⟩ = gl3.root 0 ∧
      gl3.convexOrderingRoot [0, 1, 0] ⟨1, by decide⟩ = gl3.root 2 ∧
      gl3.convexOrderingRoot [0, 1, 0] ⟨2, by decide⟩ = gl3.root 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [convexOrderingRoot, gl3_reflection_apply, gl3_root_apply, gl3Root]

/-- In type `A₂` the other reduced word `s_β s_α s_β` of the longest element lists the positive
roots in the opposite order `β`, `α + β`, `α`: the ordering depends on the word. -/
theorem gl3_convexOrderingRoot_bab :
    gl3.convexOrderingRoot [1, 0, 1] ⟨0, by decide⟩ = gl3.root 1 ∧
      gl3.convexOrderingRoot [1, 0, 1] ⟨1, by decide⟩ = gl3.root 2 ∧
      gl3.convexOrderingRoot [1, 0, 1] ⟨2, by decide⟩ = gl3.root 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [convexOrderingRoot, gl3_reflection_apply, gl3_root_apply, gl3Root]

/-- In coordinates of `ℤ³` the list of the word `s_α s_β s_α` is `e₁ - e₂`, `e₁ - e₃`,
`e₂ - e₃`. -/
theorem gl3_convexOrderingRoot_aba_coord :
    gl3.convexOrderingRoot [0, 1, 0] ⟨0, by decide⟩ = (1, -1, 0) ∧
      gl3.convexOrderingRoot [0, 1, 0] ⟨1, by decide⟩ = (1, 0, -1) ∧
      gl3.convexOrderingRoot [0, 1, 0] ⟨2, by decide⟩ = (0, 1, -1) :=
  gl3_convexOrderingRoot_aba

/-- The roots listed by the reduced word `s_α s_β s_α` are exactly the positive roots of
`GL₃`. -/
theorem gl3_isPos_iff_exists_convexOrderingRoot (i : Fin 6) :
    gl3Base.IsPos i ↔ ∃ r, gl3.convexOrderingRoot [0, 1, 0] r = gl3.root i := by
  obtain ⟨h0, h1, h2⟩ := gl3_convexOrderingRoot_aba
  have hall : ∀ r : Fin 3, gl3.convexOrderingRoot [0, 1, 0] r = gl3.root (![0, 2, 1] r) := by
    intro r
    fin_cases r
    · exact h0
    · exact h1
    · exact h2
  rw [gl3_isPos_iff]
  change _ ↔ ∃ r : Fin 3, _
  simp only [hall, gl3.root.injective.eq_iff]
  revert i
  decide

/-- Convexity in type `A₂`: the root `α + β` stands between `α` and `β` in the ordering of either
reduced word of the longest element. -/
theorem gl3_convexOrderingRoot_middle :
    gl3.convexOrderingRoot [0, 1, 0] ⟨1, by decide⟩ =
        gl3.convexOrderingRoot [0, 1, 0] ⟨0, by decide⟩ +
          gl3.convexOrderingRoot [0, 1, 0] ⟨2, by decide⟩ ∧
      gl3.convexOrderingRoot [1, 0, 1] ⟨1, by decide⟩ =
        gl3.convexOrderingRoot [1, 0, 1] ⟨0, by decide⟩ +
          gl3.convexOrderingRoot [1, 0, 1] ⟨2, by decide⟩ := by
  obtain ⟨h0, h1, h2⟩ := gl3_convexOrderingRoot_aba
  obtain ⟨k0, k1, k2⟩ := gl3_convexOrderingRoot_bab
  rw [h0, h1, h2, k0, k1, k2]
  exact ⟨by decide, by decide⟩

/-- The word `s_α s_α s_β` is not reduced, and its list of roots `α`, `-α`, `β` is not a list of
positive roots. -/
theorem gl3_convexOrderingRoot_aab :
    gl3.convexOrderingRoot [0, 0, 1] ⟨1, by decide⟩ = gl3.root 3 ∧ ¬ gl3Base.IsPos 3 := by
  refine ⟨?_, ?_⟩
  · simp [convexOrderingRoot, gl3_reflection_apply, gl3_root_apply, gl3Root]
  · rw [gl3_isPos_iff]
    decide

/-- The roots of a word of type `A₂` computed in the root lattice of the Cartan datum
`QuantumGroup.CartanDatum.typeA 2` go to the roots of the convex ordering in `GL₃`. -/
theorem gl3_wordRoot_typeA_two (w : List (Fin 2)) (r : Fin w.length) :
    ofRootLattice gl3 ![0, 1] ((CartanDatum.typeA 2).wordRoot w r) =
      gl3.convexOrderingRoot (w.map ![0, 1]) (r.cast (List.length_map _).symm) :=
  ofRootLattice_wordRoot gl3 _ _ (by decide) w r

/-- `s_α s_β s_α` is a reduced word of the longest element of the Weyl group of `GL₃`. -/
theorem gl3_isReducedWordOfLongest_aba : gl3Base.IsReducedWordOfLongest [0, 1, 0] := by
  refine ⟨by decide, fun i hi => ?_, gl3_card_isPos.symm⟩
  rw [gl3_isPos_iff] at hi ⊢
  rw [gl3_weylGroupToPerm_three]
  revert hi
  revert i
  decide

/-- `s_β s_α s_β` is a reduced word of the longest element of the Weyl group of `GL₃`. -/
theorem gl3_isReducedWordOfLongest_bab : gl3Base.IsReducedWordOfLongest [1, 0, 1] := by
  refine ⟨by decide, fun i hi => ?_, gl3_card_isPos.symm⟩
  rw [gl3_isPos_iff] at hi ⊢
  rw [gl3_weylGroupToPerm_three]
  revert hi
  revert i
  decide

/-- The word `s_α s_α s_α` has three letters, as many as there are positive roots, but it is not a
word of the longest element: its product `s_α` sends `β` to the positive root `α + β`. -/
theorem gl3_not_isReducedWordOfLongest_aaa : ¬ gl3Base.IsReducedWordOfLongest [0, 0, 0] := by
  rintro ⟨-, h, -⟩
  refine h 1 ((gl3_isPos_iff 1).2 (by decide)) ?_
  rw [gl3_weylGroupToPerm_three, gl3_isPos_iff]
  decide

/-- The product of the word `s_{α+β} s_{α+β} s_{α+β}` is the longest element and the word has
three letters, but its letters are not simple reflections. -/
theorem gl3_not_isReducedWordOfLongest_ccc :
    gl3Base.IsLongestElement ([2, 2, 2].map (weylGroup.ofIdx gl3)).prod ∧
      ¬ gl3Base.IsReducedWordOfLongest [2, 2, 2] := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [gl3_isPos_iff] at hi ⊢
    rw [gl3_weylGroupToPerm_three]
    revert hi
    revert i
    decide
  · rintro ⟨h, -, -⟩
    exact absurd (h 2 (by simp)) (by decide)

/-- The word `s_α s_β` of a Coxeter element is too short to be a word of the longest element. -/
theorem gl3_not_isReducedWordOfLongest_ab : ¬ gl3Base.IsReducedWordOfLongest [0, 1] := by
  rintro ⟨-, -, h⟩
  rw [gl3_card_isPos] at h
  exact absurd h (by decide)

/-- The word `s_α s_β s_α s_α s_α` is a word of the longest element in the simple reflections,
but it is not reduced: it has five letters, and there are three positive roots. -/
theorem gl3_not_isReducedWordOfLongest_abaaa :
    (∀ i ∈ [0, 1, 0, 0, 0], i ∈ gl3Base.support) ∧
      gl3Base.IsLongestElement ([0, 1, 0, 0, 0].map (weylGroup.ofIdx gl3)).prod ∧
        ¬ gl3Base.IsReducedWordOfLongest [0, 1, 0, 0, 0] := by
  refine ⟨by decide, fun i hi => ?_, ?_⟩
  · rw [gl3_isPos_iff] at hi ⊢
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
      Equiv.Perm.mul_apply, gl3_weylGroupToPerm_ofIdx]
    revert hi
    revert i
    decide
  · rintro ⟨-, -, h⟩
    rw [gl3_card_isPos] at h
    exact absurd h (by decide)

/-- In type `A₂` every word of the longest element in the simple reflections has at least three
letters. -/
theorem gl3_three_le_length {l : List (Fin 6)} (hl : ∀ j ∈ l, j ∈ gl3Base.support)
    (hlong : gl3Base.IsLongestElement (l.map (weylGroup.ofIdx gl3)).prod) : 3 ≤ l.length :=
  gl3_card_isPos ▸ card_isPos_le_length gl3Base hl hlong

end GL3

end RootPairing.ConvexOrderingSanity
