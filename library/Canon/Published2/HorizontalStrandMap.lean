/-
Homomorphisms from the algebra of horizontal chord diagrams: the universal property and the maps
that replace strands by parallel copies.
-/
import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Published2.ChordDiagram.InfinitesimalBraid

/-!
# Maps between algebras of horizontal chord diagrams

A map `f` from `n` strands to `m` strands, which need not be defined everywhere, gives a
homomorphism from the algebra `A_h(m)` of horizontal chord diagrams on `m` strands to `A_h(n)`:
every strand is replaced by the strands that `f` puts over it. Doubling a strand, deleting one,
permuting the strands and adding a strand without chords are of this form.

## Main definitions

* `Published2.HorizontalStrandMap.lift k n`: the universal property of `A_h(n)`.
* `Published2.HorizontalStrandMap.strandMap k f`: the homomorphism given by a map of strands.
* `Published2.HorizontalStrandMap.strandMapSeries k f`: its extension to the completions.
-/

open ChordDiagram HorizontalAlgebra

namespace Published2.HorizontalStrandMap

variable (k : Type*) [CommRing k] {m n : ℕ}

/-- The images of the chords under a homomorphism satisfy the infinitesimal pure braid relations. -/
theorem isInfinitesimalBraidFamily_map {A : Type*} [Semiring A] [Algebra k A]
    (φ : HorizontalAlgebra k n →ₐ[k] A) :
    IsInfinitesimalBraidFamily fun i j => if h : i = j then 0 else φ (chord k i j h) where
  symm hij := by rw [dif_neg hij, dif_neg hij.symm, chord_comm]
  commute_add hij hil hjl := by
    rw [dif_neg hij, dif_neg hil, dif_neg hjl, ← map_add]
    exact Commute.map (chord_mul_add _ _ _ hij hil hjl) φ
  commute hij hlr hil hir hjl hjr := by
    rw [dif_neg hij, dif_neg hlr]
    exact Commute.map (chord_mul_chord_of_disjoint _ _ _ _ hij hlr hil hir hjl hjr) φ

/-- The **universal property of the algebra `A_h(n)` of horizontal chord diagrams**: the
homomorphisms from `A_h(n)` to an algebra `A` correspond to the families of elements `t i j` of `A`
with `t i i = 0` that satisfy the infinitesimal pure braid relations. The homomorphism takes the
chord between two strands `i` and `j` to `t i j`.

See more: cdm-vassiliev-book p.161
See more: cdm-vassiliev-book p.162 -/
noncomputable def lift (n : ℕ) {A : Type*} [Semiring A] [Algebra k A] :
    {t : Fin n → Fin n → A // IsInfinitesimalBraidFamily t ∧ ∀ i, t i i = 0} ≃
      (HorizontalAlgebra k n →ₐ[k] A) where
  toFun t := liftFamily t.1
    (fun i j => by
      by_cases h : i = j
      · rw [h]
      · exact t.2.1.symm h)
    (fun _ _ _ hij hil hjl => (t.2.1.commute_add hij hil hjl).eq)
    fun _ _ _ _ hij hlm hil him hjl hjm => (t.2.1.commute hij hlm hil him hjl hjm).eq
  invFun φ := ⟨_, isInfinitesimalBraidFamily_map k φ, fun _ => dif_pos rfl⟩
  left_inv t := Subtype.ext <| funext fun i => funext fun j => by
    by_cases h : i = j
    · subst h
      exact (dif_pos rfl).trans (t.2.2 i).symm
    · exact (dif_neg h).trans (liftFamily_chord _ _ _ _ i j h)
  right_inv φ := algHom_ext fun c => by
    obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
    exact (liftFamily_chord _ _ _ _ i j h).trans (dif_neg h)

/-- The sums of the elements of a family over the strands that a map `f` puts over two strands
satisfy the infinitesimal pure braid relations when the family does. -/
theorem isInfinitesimalBraidFamily_sum {ι κ A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    [Semiring A] {t : ι → ι → A} (ht : IsInfinitesimalBraidFamily t) (f : ι → Option κ) :
    IsInfinitesimalBraidFamily fun i j => ∑ a with f a = some i, ∑ b with f b = some j, t a b := by
  have hne : ∀ {i j : κ} {a b : ι}, i ≠ j → a ∈ ({a | f a = some i} : Finset ι) →
      b ∈ ({b | f b = some j} : Finset ι) → a ≠ b := by
    rintro i j a _ hij ha hb rfl
    exact hij (Option.some_injective _ ((Finset.mem_filter.1 ha).2.symm.trans
      (Finset.mem_filter.1 hb).2))
  refine ⟨fun {i j} hij => ?_, fun {i j l} hij hil hjl => ?_,
    fun {i j l r} hij hlr hil hir hjl hjr => ?_⟩
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ht.symm (hne hij ha hb)
  · refine Commute.sum_left _ _ _ fun a ha => Commute.sum_left _ _ _ fun b hb => ?_
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb, add_add_add_comm,
      ← Finset.sum_add_distrib]
    refine (Commute.sum_right _ _ _ fun c hc => ht.commute_add (hne hij ha hb) (hne hil ha hc)
      (hne hjl hb hc)).add_right (Commute.add_right ?_ ?_)
    · refine Commute.sum_right _ _ _ fun a' ha' => Commute.sum_right _ _ _ fun c hc => ?_
      rw [Finset.mem_erase] at ha'
      exact ht.commute (hne hij ha hb) (hne hil ha'.2 hc) ha'.1.symm (hne hil ha hc)
        (hne hij ha'.2 hb).symm (hne hjl hb hc)
    · refine Commute.sum_right _ _ _ fun b' hb' => Commute.sum_right _ _ _ fun c hc => ?_
      rw [Finset.mem_erase] at hb'
      exact ht.commute (hne hij ha hb) (hne hjl hb'.2 hc) (hne hij ha hb'.2) (hne hil ha hc)
        hb'.1.symm (hne hjl hb hc)
  · refine Commute.sum_left _ _ _ fun a ha => Commute.sum_left _ _ _ fun b hb =>
      Commute.sum_right _ _ _ fun c hc => Commute.sum_right _ _ _ fun d hd => ?_
    exact ht.commute (hne hij ha hb) (hne hlr hc hd) (hne hil ha hc) (hne hir ha hd) (hne hjl hb hc)
      (hne hjr hb hd)

/-- The sums of the chords between the copies of two strands satisfy the infinitesimal pure braid
relations. -/
theorem isInfinitesimalBraidFamily_chords (f : Fin n → Option (Fin m)) :
    IsInfinitesimalBraidFamily fun i j => ∑ a with f a = some i, ∑ b with f b = some j,
      if h : a = b then 0 else chord k a b h :=
  isInfinitesimalBraidFamily_sum (isInfinitesimalBraidFamily_map k (AlgHom.id k _)) f

/-- The **homomorphism given by a map of strands**. Let `f` be a map from `n` strands to `m` strands
that need not be defined everywhere. Every strand `i` of a horizontal chord diagram on `m` strands
is replaced by its copies, the strands `a` with `f a = i`, and the diagram goes to the sum of its
liftings to the new strands: the chord between `i` and `j` goes to the sum of the chords between a
copy of `i` and a copy of `j`. A diagram with a chord at a strand without copies goes to zero, and a
strand at which `f` is not defined is added without chords.

See more: cdm-vassiliev-book p.273
See more: cdm-vassiliev-book p.310
Convention: the source has all chord diagrams on vertical strands, and replaces, deletes, doubles and permutes strands. -/
noncomputable def strandMap (f : Fin n → Option (Fin m)) :
    HorizontalAlgebra k m →ₐ[k] HorizontalAlgebra k n :=
  liftFamily
    (fun i j => ∑ a with f a = some i, ∑ b with f b = some j,
      if h : a = b then 0 else chord k a b h)
    (fun i j => by
      by_cases hij : i = j
      · rw [hij]
      · exact (isInfinitesimalBraidFamily_chords k f).symm hij)
    (fun _ _ _ hij hil hjl => ((isInfinitesimalBraidFamily_chords k f).commute_add hij hil hjl).eq)
    fun _ _ _ _ hij hlr hil hir hjl hjr =>
      ((isInfinitesimalBraidFamily_chords k f).commute hij hlr hil hir hjl hjr).eq

/-- A chord goes to the sum of the chords between the copies of its strands. -/
theorem strandMap_chord (f : Fin n → Option (Fin m)) (i j : Fin m) (hij : i ≠ j) :
    strandMap k f (chord k i j hij) = ∑ a with f a = some i, ∑ b with f b = some j,
      if h : a = b then 0 else chord k a b h :=
  liftFamily_chord _ _ _ _ i j hij

/-- The homomorphism of a map of strands keeps the number of chords. -/
theorem strandMap_mem_gradedPart (f : Fin n → Option (Fin m)) {d : ℕ} {x : HorizontalAlgebra k m}
    (hx : x ∈ gradedPart k m d) : strandMap k f x ∈ gradedPart k n d := by
  have h1 : (Submodule.span k (Set.range (ι k))).map (strandMap k f).toLinearMap ≤
      Submodule.span k (Set.range (ι k)) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
    change strandMap k f (chord k i j h) ∈ _
    rw [strandMap_chord]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    split_ifs with hab
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨_, rfl⟩
  have h2 := Submodule.mem_map_of_mem (f := (strandMap k f).toLinearMap) hx
  rw [gradedPart_eq_pow, Submodule.map_pow] at h2
  rw [gradedPart_eq_pow]
  exact pow_le_pow_left' h1 d h2

/-- The homomorphism of a map of strands **on series of horizontal chord diagrams**, the elements of
the completion of `A_h(m)` by the number of chords. It is applied to the term of every degree.

See more: cdm-vassiliev-book p.310 -/
noncomputable def strandMapSeries (f : Fin n → Option (Fin m)) :
    GradedCompletion (gradedPart k m) →ₐ[k] GradedCompletion (gradedPart k n) :=
  GradedCompletion.map (strandMap k f) fun _ _ => strandMap_mem_gradedPart k f

end Published2.HorizontalStrandMap
