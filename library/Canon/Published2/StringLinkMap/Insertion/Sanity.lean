/-
Tests for adding a strand to a string link map.
-/
import Canon.Published2.StringLinkMap.Insertion
import Canon.Published2.StringLinkMap.Sanity

/-!
# Tests for adding a strand

* A strand that was deleted can be added again.
* Deleting the new strand gives back the class of the string link map at the start.
* Paths that are homotopic in the complement give the same class.
* A path that runs once around a vertical strand and a vertical path give different classes.
-/

namespace Published2.StringLinkMap.InsertionTest

open Set unitInterval
open DiscStringLink (cylinder centres openDisc)
open Published2.StringLinkMap.Sanity

variable {n : ℕ} {q : Fin (n + 1) → ℂ} {k : Fin (n + 1)}

/-- Example. A strand that was deleted can be added again. -/
theorem insertClass_restrict (δ : StringLinkMap q) :
    insertClass k (δ.restrict k.succAboveEmb) (δ.strand k) (strand_mem_complement δ k) =
      Quotient.mk _ δ := by
  refine ((mk_eq_insertClass_iff k _ _ _).2 ?_).symm
  have h : k.insertNth (α := fun i => Path ((q i, 0) : ℂ × ℝ) (q i, 1)) (δ.strand k)
      (δ.restrict k.succAboveEmb).strand = δ.strand := Fin.insertNth_self_removeNth k δ.strand
  rw [h]
  exact (linkHomotopy q).refl δ

variable {γ : StringLinkMap fun j => q (k.succAbove j)} {l l' : Path ((q k, 0) : ℂ × ℝ) (q k, 1)}
  {hl : ∀ t, l t ∈ γ.complement} {hl' : ∀ t, l' t ∈ γ.complement}

/-- Property. After the new strand is deleted, the string link map at the start is left, up to link
homotopy. -/
theorem linkHomotopy_restrict_of_mk_eq {δ : StringLinkMap q}
    (h : Quotient.mk _ δ = insertClass k γ l hl) :
    linkHomotopy _ (δ.restrict k.succAboveEmb) γ := by
  obtain ⟨H, hc, hm, he, hs, hd⟩ := (mk_eq_insertClass_iff k γ l hl).1 h
  refine ⟨fun j => H (k.succAbove j), fun j => hc _, fun j => hm _, fun j => he _, fun j s h => ?_,
    fun t ht i j hij => hd t ht _ _ fun h => hij (k.succAbove_right_injective h)⟩
  have := hs (k.succAbove j) s h
  beta_reduce at this
  rwa [Fin.insertNth_apply_succAbove] at this

/-- Property. Paths that are homotopic in the complement give the same class. -/
theorem insertClass_eq_of_homotopy (F : l.Homotopy l') (hF : ∀ w, F w ∈ γ.complement) :
    insertClass k γ l hl = insertClass k γ l' hl' := by
  obtain ⟨δ, hδ⟩ := Quotient.exists_rep (insertClass k γ l hl)
  rw [← hδ]
  exact (mk_eq_insertClass_iff k γ l' hl').2
    (((mk_eq_insertClass_iff k γ l hl).1 hδ).trans (linkHomotopic_insertNth k γ F hF))

/-- Non-example. Different paths in the complement of one vertical strand can give different
classes. -/
theorem exists_insertClass_ne :
    ∃ (γ : StringLinkMap fun j => centres DiscStringLink.twistPts (Fin.succAbove 1 j))
      (l l' : Path ((centres DiscStringLink.twistPts 1, 0) : ℂ × ℝ)
        (centres DiscStringLink.twistPts 1, 1))
      (hl : ∀ t, l t ∈ γ.complement) (hl' : ∀ t, l' t ∈ γ.complement),
      insertClass 1 γ l hl ≠ insertClass 1 γ l' hl' := by
  let δ := ofStringLink DiscStringLink.twist
  let δ' := ofStringLink (.trivial DiscStringLink.twistPts)
  have h : δ.restrict (Fin.succAboveEmb 1) = δ'.restrict (Fin.succAboveEmb 1) := by
    refine Sanity.ext fun i t => ?_
    fin_cases i
    rfl
  have h' (γ) (hγ : γ = δ'.restrict (Fin.succAboveEmb 1)) (hl) :
      insertClass 1 γ (δ'.strand 1) hl = Quotient.mk _ δ' := by
    subst hγ
    exact insertClass_restrict δ'
  refine ⟨δ.restrict (Fin.succAboveEmb 1), δ.strand 1, δ'.strand 1, strand_mem_complement δ 1,
    h ▸ strand_mem_complement δ' 1, fun e => ?_⟩
  rw [h' _ h] at e
  exact DiscStringLink.mk_twist_ne_one (linkHomotopy_ofStringLink_iff.1
    (Quotient.exact ((insertClass_restrict δ).symm.trans e)))

end Published2.StringLinkMap.InsertionTest
