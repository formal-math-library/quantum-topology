import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.MatrixProduct
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Relations

/-!
# The relations have zero localization matrix

As soon as the simple roots are nonzero, every relation of the Soergel calculus has zero matrix,
hence so does every consequence of the relations: the matrix of a morphism is well defined.

## Main results

* `CoxeterMatrix.Realization.matrixEntry_eq_zero_of_mem_relationCombinations`.
-/

noncomputable section

open Module
open CoxeterSystem (braidWord)

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-! ### The relations -/

theorem IsDefiningRelation.mem_graphCombinations {x y : List B} {n : ℤ} {c : P.LayerAlgebra}
    (hc : P.IsDefiningRelation cs x y n c) : c ∈ P.graphCombinations x y n := by
  rcases hc with ⟨g, g', y⟩ | ⟨i, f, g⟩ | ⟨i, t, f⟩ | ⟨i, j, f, g⟩ | _ | _ |
    ⟨s, i, f, f', g, hf, hg⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨J, hJ, hfin, hroot, hx, hy, hc', hzero⟩
  case multiColour => exact Submodule.span_mono (Set.image_mono fun _ h => h.1) hc'
  case boxOne =>
    exact Submodule.sub_mem _ (word_mem (by
      simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
        Generator.top, Generator.degree])) (one_mem_graphCombinations _)
  case unitLeft | unitRight | counitLeft | counitRight =>
    exact Submodule.sub_mem _ (word_mem (by
      simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
        Generator.top, Generator.degree])) (one_mem_graphCombinations _)
  all_goals
    repeat' first | apply Submodule.sub_mem | apply Submodule.smul_mem | refine word_mem ?_
    all_goals
      simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
        Generator.top, Generator.degree, List.append_assoc]

theorem matrixEntry_interchange (g g' : P.Generator) (y : List B) {e f : List Bool}
    (he : e.length = (g.bottom ++ (y ++ g'.bottom)).length)
    (hf : f.length = (g.top ++ (y ++ g'.top)).length) :
    matrixEntry cs e f
      (word [⟨[], g, y ++ g'.bottom⟩, ⟨g.top ++ y, g', []⟩] -
        word [⟨g.bottom ++ y, g', []⟩, ⟨[], g, y ++ g'.top⟩]) = 0 := by
  simp only [List.length_append] at he hf
  obtain ⟨e₁, e₂, e₃, rfl, he₁, he₂, he₃⟩ : ∃ e₁ e₂ e₃, e = e₁ ++ (e₂ ++ e₃) ∧
      e₁.length = g.bottom.length ∧ e₂.length = y.length ∧ e₃.length = g'.bottom.length :=
    ⟨e.take g.bottom.length, (e.drop g.bottom.length).take y.length,
      (e.drop g.bottom.length).drop y.length, by simp, by simp; omega, by simp; omega,
      by simp; omega⟩
  obtain ⟨f₁, f₂, f₃, rfl, hf₁, hf₂, hf₃⟩ : ∃ f₁ f₂ f₃, f = f₁ ++ (f₂ ++ f₃) ∧
      f₁.length = g.top.length ∧ f₂.length = y.length ∧ f₃.length = g'.top.length :=
    ⟨f.take g.top.length, (f.drop g.top.length).take y.length,
      (f.drop g.top.length).drop y.length, by simp, by simp; omega, by simp; omega,
      by simp; omega⟩
  have hA : ∀ z : List Bool, z.length = (g.top ++ (y ++ g'.bottom)).length →
      z ≠ f₁ ++ (e₂ ++ e₃) →
      Layer.entry (P := P) cs ⟨[], g, y ++ g'.bottom⟩ (e₁ ++ (e₂ ++ e₃)) z *
        Layer.entry (P := P) cs ⟨g.top ++ y, g', []⟩ z (f₁ ++ (f₂ ++ f₃)) = 0 := by
    intro z hz hne
    simp only [List.length_append] at hz
    obtain ⟨z₁, z₂, z₃, rfl, hz₁, hz₂, hz₃⟩ : ∃ z₁ z₂ z₃, z = z₁ ++ (z₂ ++ z₃) ∧
        z₁.length = g.top.length ∧ z₂.length = y.length ∧ z₃.length = g'.bottom.length :=
      ⟨z.take g.top.length, (z.drop g.top.length).take y.length,
        (z.drop g.top.length).drop y.length, by simp, by simp; omega, by simp; omega,
        by simp; omega⟩
    rw [← List.nil_append (e₁ ++ (e₂ ++ e₃)), ← List.nil_append (z₁ ++ (z₂ ++ z₃)),
      Layer.entry_append [] _ g rfl rfl he₁ hz₁]
    rw [List.nil_append,
      show z₁ ++ (z₂ ++ z₃) = (z₁ ++ z₂) ++ (z₃ ++ []) by simp,
      show f₁ ++ (f₂ ++ f₃) = (f₁ ++ f₂) ++ (f₃ ++ []) by simp,
      Layer.entry_append _ _ g' (by simp [hz₁, hz₂]) (by simp [hf₁, hf₂]) hz₃ hf₃]
    split_ifs with h₁ h₂ <;> try simp
    obtain ⟨rfl, -⟩ := List.append_inj h₂.1 (hz₁.trans hf₁.symm)
    exact absurd (by rw [h₁.2]) hne
  have hB : ∀ z : List Bool, z.length = (g.bottom ++ (y ++ g'.top)).length →
      z ≠ e₁ ++ (e₂ ++ f₃) →
      Layer.entry (P := P) cs ⟨g.bottom ++ y, g', []⟩ (e₁ ++ (e₂ ++ e₃)) z *
        Layer.entry (P := P) cs ⟨[], g, y ++ g'.top⟩ z (f₁ ++ (f₂ ++ f₃)) = 0 := by
    intro z hz hne
    simp only [List.length_append] at hz
    obtain ⟨z₁, z₂, z₃, rfl, hz₁, hz₂, hz₃⟩ : ∃ z₁ z₂ z₃, z = z₁ ++ (z₂ ++ z₃) ∧
        z₁.length = g.bottom.length ∧ z₂.length = y.length ∧ z₃.length = g'.top.length :=
      ⟨z.take g.bottom.length, (z.drop g.bottom.length).take y.length,
        (z.drop g.bottom.length).drop y.length, by simp, by simp; omega, by simp; omega,
        by simp; omega⟩
    rw [show e₁ ++ (e₂ ++ e₃) = (e₁ ++ e₂) ++ (e₃ ++ []) by simp,
      show z₁ ++ (z₂ ++ z₃) = (z₁ ++ z₂) ++ (z₃ ++ []) by simp,
      Layer.entry_append _ _ g' (by simp [he₁, he₂]) (by simp [hz₁, hz₂]) he₃ hz₃,
      show (z₁ ++ z₂) ++ (z₃ ++ []) = [] ++ (z₁ ++ (z₂ ++ z₃)) by simp,
      ← List.nil_append (f₁ ++ (f₂ ++ f₃)),
      Layer.entry_append [] _ g rfl rfl hz₁ hf₁]
    split_ifs with h₁ h₂ <;> try simp
    obtain ⟨rfl, rfl⟩ := List.append_inj h₁.1 (he₁.trans hz₁.symm)
    obtain ⟨-, rfl⟩ := List.append_inj h₂.2 (he₂.trans hf₂.symm)
    exact absurd rfl hne
  rw [map_sub, matrixEntry_word, matrixEntry_word, sub_eq_zero]
  simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, wordEntry, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Layer.top,
    List.nil_append, List.append_nil, List.append_assoc]
  have hm : f₁ ++ (f₂ ++ f₃) ∈ bitLists (g.top ++ (y ++ g'.top)).length :=
    mem_bitLists.2 (by simp [hf₁, hf₂, hf₃])
  simp only [if_pos hm]
  rw [Finset.sum_eq_single (f₁ ++ (e₂ ++ e₃)),
    Finset.sum_eq_single (e₁ ++ (e₂ ++ f₃))]
  rotate_left
  · intro z hz; exact hB z (by simpa using mem_bitLists.1 hz)
  · intro hz; exact absurd (mem_bitLists.2 (by simp [he₁, he₂, hf₃])) hz
  · intro z hz; exact hA z (by simpa using mem_bitLists.1 hz)
  · intro hz; exact absurd (mem_bitLists.2 (by simp [hf₁, he₂, he₃])) hz
  have u₁ : Layer.entry (P := P) cs ⟨[], g, y ++ g'.bottom⟩ (e₁ ++ (e₂ ++ e₃))
      (f₁ ++ (e₂ ++ e₃)) = g.entry cs e₁ f₁ := by
    rw [← List.nil_append (e₁ ++ _), ← List.nil_append (f₁ ++ _),
      Layer.entry_append [] _ g rfl rfl he₁ hf₁, if_pos ⟨rfl, rfl⟩, subexpression,
      fractionAction_one, RingHom.id_apply]
  have u₂ : Layer.entry (P := P) cs ⟨[], g, y ++ g'.top⟩ (e₁ ++ (e₂ ++ f₃))
      (f₁ ++ (f₂ ++ f₃)) = if e₂ = f₂ then g.entry cs e₁ f₁ else 0 := by
    rw [← List.nil_append (e₁ ++ _), ← List.nil_append (f₁ ++ _),
      Layer.entry_append [] _ g rfl rfl he₁ hf₁, subexpression, fractionAction_one]
    simp
  rw [u₁, u₂, show f₁ ++ (e₂ ++ e₃) = (f₁ ++ e₂) ++ (e₃ ++ []) by simp,
    show f₁ ++ (f₂ ++ f₃) = (f₁ ++ f₂) ++ (f₃ ++ []) by simp,
    Layer.entry_append _ _ g' (by simp [hf₁, he₂]) (by simp [hf₁, hf₂]) he₃ hf₃,
    show e₁ ++ (e₂ ++ e₃) = (e₁ ++ e₂) ++ (e₃ ++ []) by simp,
    show e₁ ++ (e₂ ++ f₃) = (e₁ ++ e₂) ++ (f₃ ++ []) by simp,
    Layer.entry_append _ _ g' (by simp [he₁, he₂]) (by simp [he₁, he₂]) he₃ hf₃]
  by_cases hy : e₂ = f₂
  · subst hy
    by_cases h0 : g.entry cs e₁ f₁ = 0
    · simp [h0]
    · simp only [and_self, if_true, subexpression_append hf₁, subexpression_append he₁,
        g.subexpression_eq_of_entry_ne_zero h0, mul_comm]
  · simp [hy]

set_option maxHeartbeats 800000 in
theorem IsDefiningRelation.matrixEntry_eq_zero (hα : ∀ s, P.fractionRoot s ≠ 0) {x y : List B}
    {n : ℤ} {c : P.LayerAlgebra} (hc : P.IsDefiningRelation cs x y n c) {e f : List Bool}
    (he : e.length = x.length) (hf : f.length = y.length) : matrixEntry cs e f c = 0 := by
  rcases hc with ⟨g, g', y⟩ | ⟨i, p, q⟩ | ⟨i, t, p⟩ | ⟨i, j, p, q⟩ | _ | ⟨s⟩ |
    ⟨s, i, p, p', q, hs, hp, hq⟩ | ⟨s⟩ | ⟨s⟩ | ⟨s⟩ | ⟨s⟩ | ⟨s⟩ | ⟨s⟩ | ⟨s⟩ | ⟨s⟩ | ⟨s⟩ |
    ⟨J, hJ, hfin, hroot, hx, hy, hc', hzero⟩
  case interchange => exact matrixEntry_interchange g g' y he hf
  case multiColour => exact hzero e f he hf
  case forcing =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 he
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hf
    have hq' : P.fractionRoot s * algebraMap (SymmetricAlgebra k (Dual k h)) (FractionRing
        (SymmetricAlgebra k (Dual k h))) q =
        algebraMap (SymmetricAlgebra k (Dual k h)) (FractionRing (SymmetricAlgebra k (Dual k h))) p
            - algebraMap (SymmetricAlgebra k (Dual k h)) (FractionRing (SymmetricAlgebra k (Dual k
            h))) p' := by
      rw [fractionRoot, ← map_mul, hq, map_sub]
    have hp' : P.fractionAction cs (cs.simple s) (algebraMap (SymmetricAlgebra k (Dual k h))
        (FractionRing (SymmetricAlgebra k (Dual k h))) p') = algebraMap (SymmetricAlgebra k (Dual k
        h)) (FractionRing (SymmetricAlgebra k (Dual k h))) p := by
      rw [fractionAction_algebraMap, hp, ← polyAction_mul_apply, cs.simple_mul_simple_self,
        polyAction_one_apply]
    simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, map_sub, matrixEntry_word, wordEntry,
      Layer.top, Generator.top,
      List.append_nil, List.nil_append, List.length_cons, List.length_nil, zero_add,
      sum_bitLists_succ]
    simp only [bitLists, Finset.sum_singleton, Layer.entry_startDot, Layer.entry_endDot,
      Layer.entry_box]
    cases a <;> cases b <;>
      simp [Generator.entry, subexpression, fractionAction_one, hp'] <;>
      linear_combination -hq'
  case boxAdd | boxMul | boxOne =>
    obtain rfl := List.eq_nil_of_length_eq_zero he
    obtain rfl := List.eq_nil_of_length_eq_zero hf
    simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, map_sub, ← word_nil, matrixEntry_word,
      wordEntry, Layer.top,
      Generator.top, List.append_nil, List.length_nil]
    simp only [bitLists, Finset.sum_singleton, Layer.entry_box]
    simp only [subexpression, List.take_nil, List.drop_nil, List.length_nil,
      fractionAction_one, RingHom.id_apply]
    simp [Generator.entry]
  case boxSMul =>
    obtain rfl := List.eq_nil_of_length_eq_zero he
    obtain rfl := List.eq_nil_of_length_eq_zero hf
    simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, map_sub, map_smul, matrixEntry_word,
      wordEntry, Layer.top,
      Generator.top, List.append_nil, List.length_nil]
    simp only [bitLists, Finset.sum_singleton, Layer.entry_box]
    simp only [subexpression, List.take_nil, List.drop_nil, List.length_nil,
      fractionAction_one, RingHom.id_apply]
    simp [Generator.entry]
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply k
        (SymmetricAlgebra k (Dual k h)) (FractionRing (SymmetricAlgebra k (Dual k h))), sub_self]
  case barbell =>
    obtain rfl := List.eq_nil_of_length_eq_zero he
    obtain rfl := List.eq_nil_of_length_eq_zero hf
    simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, map_sub, matrixEntry_word, wordEntry,
      Layer.top,
      Generator.top, List.append_nil, List.nil_append, List.length_cons, List.length_nil, zero_add,
      sum_bitLists_succ]
    simp only [bitLists, Finset.sum_singleton, Layer.entry_startDot, Layer.entry_endDot,
      Layer.entry_box]
    simp only [subexpression, List.take_nil, List.drop_nil, List.length_nil, List.take_zero,
      List.drop_zero, fractionAction_one, RingHom.id_apply]
    simp [Generator.entry]
    exact sub_eq_zero.2 rfl
  all_goals
    have hs := fractionAction_simple_root (cs := cs) (P := P) s
    have h0 := hα s
    simp only [List.length_cons, List.length_nil, zero_add] at he hf
    simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, map_sub, ← word_nil, matrixEntry_word,
      wordEntry, Layer.top,
      Generator.top, List.append_nil, List.nil_append, List.cons_append, List.length_cons,
      List.length_nil, zero_add, sum_bitLists_succ]
    simp only [bitLists, Finset.sum_singleton, Layer.entry_startDot, Layer.entry_endDot,
      Layer.entry_merge, Layer.entry_split]
    rcases e with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨d', e⟩⟩⟩⟩ <;> simp at he <;>
      rcases f with _ | ⟨a', _ | ⟨b', _ | ⟨c', _ | ⟨c'', f⟩⟩⟩⟩ <;> simp at hf
    all_goals
      simp [Generator.entry, subexpression, fractionAction_one]
    all_goals
      (try cases a) <;> (try cases b) <;> (try cases d) <;> (try cases a') <;> (try cases b') <;>
        (try cases c') <;> simp [hs, h0, fractionAction_one] <;> ring

/-- The localization matrix of a consequence of the relations is zero. -/
theorem matrixEntry_eq_zero_of_mem_relationCombinations (hd : P.IsDemazureSurjective)
    {x y : List B} {n : ℤ} {c : P.LayerAlgebra} (hc : c ∈ P.relationCombinations cs x y n)
    {e f : List Bool} (he : e.length = x.length) (hf : f.length = y.length) :
    matrixEntry cs e f c = 0 := by
  induction hc using Submodule.span_induction generalizing e f with
  | zero => simp
  | add a b _ _ ha hb => simp [ha he hf, hb he hf]
  | smul t a _ ha => simp [ha he hf]
  | mem a ha =>
    obtain ⟨u, v, l, r, m, m₁, m₂, c, pre, post, hR, hpre, hpost, -, rfl⟩ := ha
    rw [matrixEntry_mul (mul_mem_graphCombinations hpre
      (whisker_mem_graphCombinations l r hR.mem_graphCombinations) rfl) hpost he]
    refine Finset.sum_eq_zero fun g hg => ?_
    rw [matrixEntry_mul hpre (whisker_mem_graphCombinations l r hR.mem_graphCombinations) he,
      Finset.sum_mul]
    refine Finset.sum_eq_zero fun z hz => ?_
    simp only [mem_bitLists, List.length_append] at hg hz
    rw [show z = z.take l.length ++ ((z.drop l.length).take u.length ++
        (z.drop l.length).drop u.length) by simp,
      show g = g.take l.length ++ ((g.drop l.length).take v.length ++
        (g.drop l.length).drop v.length) by simp,
      matrixEntry_whisker hR.mem_graphCombinations (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp; omega) (by simp; omega),
      hR.matrixEntry_eq_zero (fractionRoot_ne_zero hd) (by simp; omega) (by simp; omega)]
    simp

end CoxeterMatrix.Realization
