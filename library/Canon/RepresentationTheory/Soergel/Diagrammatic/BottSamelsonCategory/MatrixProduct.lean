import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Localization
import Canon.RepresentationTheory.Soergel.Demazure

/-!
# Products of localization matrices

The action of `W` on `Q`, the behaviour of the matrices of the generators with respect to
subexpressions, and the two rules for matrices of graphs: the matrix of a stack is the product of
the matrices, and strands at the sides act by the identity, those on the left twisting the entries.

## Main results

* `CoxeterMatrix.Realization.matrixEntry_mul`, `CoxeterMatrix.Realization.matrixEntry_whisker`.
-/

noncomputable section

open Module
open CoxeterSystem (braidWord)

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-! ### The action on the fraction field -/

theorem fractionAction_algebraMap (w : W) (f : (SymmetricAlgebra k (Dual k h))) :
    P.fractionAction cs w (algebraMap (SymmetricAlgebra k (Dual k h)) (FractionRing
        (SymmetricAlgebra k (Dual k h))) f) = algebraMap (SymmetricAlgebra k (Dual k h))
        (FractionRing (SymmetricAlgebra k (Dual k h))) (P.polyAction cs w f) :=
  IsFractionRing.lift_algebraMap _ f

theorem fractionAction_one : P.fractionAction cs 1 = RingHom.id (FractionRing (SymmetricAlgebra k
    (Dual k h))) :=
  IsLocalization.ringHom_ext (nonZeroDivisors (SymmetricAlgebra k (Dual k h))) <| RingHom.ext fun f
      => by
    simp [fractionAction_algebraMap, polyAction_one_apply]

theorem fractionAction_mul (w w' : W) :
    P.fractionAction cs (w * w') = (P.fractionAction cs w).comp (P.fractionAction cs w') :=
  IsLocalization.ringHom_ext (nonZeroDivisors (SymmetricAlgebra k (Dual k h))) <| RingHom.ext fun f
      => by
    simp [fractionAction_algebraMap, polyAction_mul_apply]

theorem fractionAction_smul (w : W) (t : k) (q : (FractionRing (SymmetricAlgebra k (Dual k h)))) :
    P.fractionAction cs w (t • q) = t • P.fractionAction cs w q := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply k
      (SymmetricAlgebra k (Dual k h)) (FractionRing (SymmetricAlgebra k (Dual k h))),
    fractionAction_algebraMap, AlgHom.commutes]

omit [IsDomain k] in
theorem polyAction_simple_root (s : B) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ (P.root s)) =
      -SymmetricAlgebra.ι k _ (P.root s) := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  rw [← map_neg]
  congr 1
  ext v
  rw [LinearMap.dualMap_apply, preReflection_apply, map_sub, map_smul, P.root_coroot,
    smul_eq_mul, LinearMap.neg_apply]
  ring

theorem fractionAction_simple_root (s : B) :
    P.fractionAction cs (cs.simple s) (P.fractionRoot s) = -P.fractionRoot s := by
  rw [fractionRoot, fractionAction_algebraMap, polyAction_simple_root, map_neg]

omit [IsDomain k] in
theorem IsDemazureSurjective.root_ne_zero [Nontrivial k] (hd : P.IsDemazureSurjective) (s : B) :
    P.root s ≠ 0 := fun h0 => by
  obtain ⟨v, hv⟩ := (hd s).1 1
  exact one_ne_zero (hv.symm.trans (LinearMap.congr_fun h0 v))

theorem fractionRoot_ne_zero (hd : P.IsDemazureSurjective) (s : B) : P.fractionRoot s ≠ 0 := by
  intro h0
  have h1 : SymmetricAlgebra.ι k _ (P.root s) = 0 :=
    IsFractionRing.injective (SymmetricAlgebra k (Dual k h)) (FractionRing (SymmetricAlgebra k
        (Dual k h))) (h0.trans (map_zero _).symm)
  obtain ⟨v, hv⟩ := (hd s).1 1
  have h2 := congrArg (SymmetricAlgebra.lift (Dual.eval k h v)) h1
  simp [hv] at h2

/-! ### Subexpressions -/

omit [IsDomain k] in
theorem subexpression_append {x : List B} {e : List Bool} (he : e.length = x.length)
    (y : List B) (f : List Bool) :
    subexpression cs (x ++ y) (e ++ f) = subexpression cs x e * subexpression cs y f := by
  induction x generalizing e with
  | nil => simp_all [subexpression]
  | cons s x ih =>
    obtain ⟨b, e, rfl⟩ := List.exists_cons_of_length_eq_add_one he
    simp only [List.length_cons, Nat.add_right_cancel_iff] at he
    simp [subexpression, ih he, mul_assoc]

theorem mem_bitLists {n : ℕ} {g : List Bool} : g ∈ bitLists n ↔ g.length = n := by
  induction n generalizing g with
  | zero => simp [bitLists]
  | succ n ih =>
    cases g with
    | nil => simp [bitLists]
    | cons b g => cases b <;> simp [bitLists, ih]

theorem sum_bitLists_succ {N : Type*} [AddCommMonoid N] (n : ℕ) (F : List Bool → N) :
    ∑ g ∈ bitLists (n + 1), F g =
      ∑ g ∈ bitLists n, F (false :: g) + ∑ g ∈ bitLists n, F (true :: g) := by
  rw [bitLists, Finset.sum_union, Finset.sum_image (by simp), Finset.sum_image (by simp)]
  simp [Finset.disjoint_left]

theorem sum_bitLists_append {N : Type*} [AddCommMonoid N] {a b m n : ℕ} {el er : List Bool}
    (hl : el.length = a) (hr : er.length = b) (hn : n = a + (m + b)) (F : List Bool → N)
    (hF : ∀ gl g gr : List Bool, gl.length = a → g.length = m → gr.length = b →
      gl ≠ el ∨ gr ≠ er → F (gl ++ (g ++ gr)) = 0) :
    ∑ g ∈ bitLists n, F g = ∑ g ∈ bitLists m, F (el ++ (g ++ er)) := by
  classical
  rw [← Finset.sum_image (f := F) (g := fun g => el ++ (g ++ er)) (by intro x _ y _ h; simpa using
      h)]
  refine (Finset.sum_subset ?_ ?_).symm
  · simp only [Finset.subset_iff, Finset.mem_image, mem_bitLists]
    rintro _ ⟨g, hg, rfl⟩
    simp [hl, hr, hg, hn]
  · intro g hg hg'
    rw [mem_bitLists] at hg
    have hsplit : g = g.take a ++ ((g.drop a).take m ++ (g.drop a).drop m) := by simp
    rw [hsplit]
    refine hF _ _ _ (by simp; omega) (by simp; omega) (by simp; omega) ?_
    by_contra! hc
    refine hg' (Finset.mem_image.2 ⟨(g.drop a).take m, mem_bitLists.2 (by simp; omega), ?_⟩)
    rw [← hc.1, ← hc.2]
    exact hsplit.symm

/-! ### Generators and layers -/

theorem Generator.subexpression_eq_of_entry_ne_zero (g : P.Generator) {e f : List Bool}
    (h0 : g.entry cs e f ≠ 0) : subexpression cs g.bottom e = subexpression cs g.top f := by
  rcases g with s | s | s | s | ⟨s, t, hst, hm⟩ | ⟨i, p⟩
  · rcases e with _ | ⟨a, e⟩ <;> rcases f with _ | ⟨c, _ | ⟨c', f⟩⟩ <;>
      simp_all [Generator.entry, Generator.bottom, Generator.top, subexpression]
    all_goals cases c <;> simp_all
  · rcases f with _ | ⟨a, f⟩ <;> rcases e with _ | ⟨c, _ | ⟨c', e⟩⟩ <;>
      simp_all [Generator.entry, Generator.bottom, Generator.top, subexpression]
    all_goals cases c <;> simp_all
  · rcases e with _ | ⟨a, _ | ⟨b, _ | ⟨b', e⟩⟩⟩ <;> rcases f with _ | ⟨c, _ | ⟨c', f⟩⟩ <;>
      try simp [Generator.entry] at h0
    cases a <;> cases b <;> cases c <;>
      simp_all [Generator.bottom, Generator.top, subexpression]
  · rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨b', f⟩⟩⟩ <;> rcases e with _ | ⟨c, _ | ⟨c', e⟩⟩ <;>
      try simp [Generator.entry] at h0
    cases a <;> cases b <;> cases c <;>
      simp_all [Generator.bottom, Generator.top, subexpression]
  · simp only [Generator.entry, ne_eq, ite_eq_right_iff, Classical.not_imp] at h0
    exact h0.1.2.2
  · rcases e with _ | ⟨a, e⟩ <;> rcases f with _ | ⟨c, f⟩ <;>
      simp_all [Generator.entry, Generator.bottom, Generator.top, subexpression]

theorem Layer.entry_append (l r : List B) (g : P.Generator) {el eg er fl fg fr : List Bool}
    (hl : el.length = l.length) (hl' : fl.length = l.length) (hb : eg.length = g.bottom.length)
    (ht : fg.length = g.top.length) :
    Layer.entry (P := P) cs ⟨l, g, r⟩ (el ++ (eg ++ er)) (fl ++ (fg ++ fr)) =
      if el = fl ∧ er = fr then P.fractionAction cs (subexpression cs l el) (g.entry cs eg fg)
      else 0 := by
  simp [Layer.entry, List.drop_append, ← hl, hl.trans hl'.symm,
    ← hb, ← ht, List.drop_of_length_le]

theorem Layer.entry_startDot (l r : List B) (s : B) (e f : List Bool) :
    Layer.entry (P := P) cs ⟨l, .startDot s, r⟩ e f =
      if e.take l.length = f.take l.length ∧ e.drop l.length = f.drop (l.length + 1) then
        P.fractionAction cs (subexpression cs l (e.take l.length))
          ((.startDot s : P.Generator).entry cs ((e.drop l.length).take 0) ((f.drop l.length).take
              1))
      else 0 :=
  rfl

theorem Layer.entry_endDot (l r : List B) (s : B) (e f : List Bool) :
    Layer.entry (P := P) cs ⟨l, .endDot s, r⟩ e f =
      if e.take l.length = f.take l.length ∧ e.drop (l.length + 1) = f.drop l.length then
        P.fractionAction cs (subexpression cs l (e.take l.length))
          ((.endDot s : P.Generator).entry cs ((e.drop l.length).take 1) ((f.drop l.length).take 0))
      else 0 :=
  rfl

theorem Layer.entry_merge (l r : List B) (s : B) (e f : List Bool) :
    Layer.entry (P := P) cs ⟨l, .merge s, r⟩ e f =
      if e.take l.length = f.take l.length ∧ e.drop (l.length + 2) = f.drop (l.length + 1) then
        P.fractionAction cs (subexpression cs l (e.take l.length))
          ((.merge s : P.Generator).entry cs ((e.drop l.length).take 2) ((f.drop l.length).take 1))
      else 0 :=
  rfl

theorem Layer.entry_split (l r : List B) (s : B) (e f : List Bool) :
    Layer.entry (P := P) cs ⟨l, .split s, r⟩ e f =
      if e.take l.length = f.take l.length ∧ e.drop (l.length + 1) = f.drop (l.length + 2) then
        P.fractionAction cs (subexpression cs l (e.take l.length))
          ((.split s : P.Generator).entry cs ((e.drop l.length).take 1) ((f.drop l.length).take 2))
      else 0 :=
  rfl

theorem Layer.entry_box (l r : List B) (i : ℤ) (p : SymmetricAlgebra.doubledIntGrading k (Dual k h)
    i) (e f : List Bool) :
    Layer.entry (P := P) cs ⟨l, .box i p, r⟩ e f =
      if e.take l.length = f.take l.length ∧ e.drop l.length = f.drop l.length then
        P.fractionAction cs (subexpression cs l (e.take l.length))
          ((.box i p : P.Generator).entry cs ((e.drop l.length).take 0) ((f.drop l.length).take 0))
      else 0 :=
  rfl

theorem Layer.entry_whisker (a : P.Layer) {l r : List B} {el e er fl f fr : List Bool}
    (hl : el.length = l.length) (hl' : fl.length = l.length) (he : e.length = a.bottom.length)
    (hf : f.length = a.top.length) :
    (a.whisker l r).entry cs (el ++ (e ++ er)) (fl ++ (f ++ fr)) =
      if el = fl ∧ er = fr then P.fractionAction cs (subexpression cs l el) (a.entry cs e f)
      else 0 := by
  obtain ⟨la, g, ra⟩ := a
  simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, Layer.bottom, Layer.top,
    List.length_append] at he hf
  obtain ⟨e₁, e₂, rfl, he₁⟩ : ∃ e₁ e₂, e = e₁ ++ e₂ ∧ e₁.length = la.length :=
    ⟨e.take la.length, e.drop la.length, by simp, by simp; omega⟩
  obtain ⟨f₁, f₂, rfl, hf₁⟩ : ∃ f₁ f₂, f = f₁ ++ f₂ ∧ f₁.length = la.length :=
    ⟨f.take la.length, f.drop la.length, by simp, by simp; omega⟩
  simp only [List.length_append, he₁, hf₁, Nat.add_left_cancel_iff] at he hf
  obtain ⟨e₃, e₄, rfl, he₃⟩ : ∃ e₃ e₄, e₂ = e₃ ++ e₄ ∧ e₃.length = g.bottom.length :=
    ⟨e₂.take g.bottom.length, e₂.drop g.bottom.length, by simp, by simp; omega⟩
  obtain ⟨f₃, f₄, rfl, hf₃⟩ : ∃ f₃ f₄, f₂ = f₃ ++ f₄ ∧ f₃.length = g.top.length :=
    ⟨f₂.take g.top.length, f₂.drop g.top.length, by simp, by simp; omega⟩
  simp only [List.length_append, he₃, hf₃, Nat.add_left_cancel_iff] at he hf
  rw [Layer.entry_append la ra g he₁ hf₁ he₃ hf₃]
  simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, Layer.whisker]
  rw [show el ++ (e₁ ++ (e₃ ++ e₄) ++ er) = (el ++ e₁) ++ (e₃ ++ (e₄ ++ er)) by simp,
    show fl ++ (f₁ ++ (f₃ ++ f₄) ++ fr) = (fl ++ f₁) ++ (f₃ ++ (f₄ ++ fr)) by simp,
    Layer.entry_append _ _ g (by simp [hl, he₁]) (by simp [hl', hf₁]) he₃ hf₃]
  have h₁ : el ++ e₁ = fl ++ f₁ ↔ el = fl ∧ e₁ = f₁ :=
    ⟨fun hh => List.append_inj hh (hl.trans hl'.symm), fun hh => by rw [hh.1, hh.2]⟩
  have h₂ : e₄ ++ er = f₄ ++ fr ↔ e₄ = f₄ ∧ er = fr :=
    ⟨fun hh => List.append_inj hh (he.trans hf.symm), fun hh => by rw [hh.1, hh.2]⟩
  simp only [h₁, h₂, subexpression_append hl, fractionAction_mul, RingHom.comp_apply]
  by_cases hh : el = fl ∧ er = fr
  · by_cases hh' : e₁ = f₁ ∧ e₄ = f₄
    · simp [hh, hh']
    · rw [if_neg (by tauto), if_pos hh, if_neg hh', map_zero]
  · rw [if_neg (by tauto), if_neg hh]

theorem Layer.subexpression_eq_of_entry_ne_zero (a : P.Layer) {e f : List Bool}
    (he : e.length = a.bottom.length) (hf : f.length = a.top.length)
    (h0 : a.entry cs e f ≠ 0) : subexpression cs a.bottom e = subexpression cs a.top f := by
  obtain ⟨la, g, ra⟩ := a
  simp only [Layer.entry, ne_eq, ite_eq_right_iff, Classical.not_imp] at h0
  simp only [Layer.left_mk, Layer.gen_mk] at h0
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h0
  simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, Layer.bottom, Layer.top,
    List.length_append] at he hf
  have hg := g.subexpression_eq_of_entry_ne_zero (cs := cs)
    (fun hz => h₃ (by rw [hz, map_zero]))
  simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, Layer.bottom, Layer.top]
  rw [← List.take_append_drop la.length e, ← List.take_append_drop la.length f,
    subexpression_append (by simp; omega), subexpression_append (by simp; omega),
    ← List.take_append_drop g.bottom.length (e.drop la.length),
    ← List.take_append_drop g.top.length (f.drop la.length),
    subexpression_append (by simp; omega), subexpression_append (by simp; omega), hg, h₁,
    List.drop_drop, List.drop_drop, h₂]

/-! ### Words and combinations -/

theorem wordEntry_append {ls ls' : List P.Layer} {x y : List B} {n : ℤ} (hls : IsGraph ls x y n)
    {e : List Bool} (he : e.length = x.length) (f : List Bool) :
    wordEntry cs (ls ++ ls') e f =
      ∑ g ∈ bitLists y.length, wordEntry cs ls e g * wordEntry cs ls' g f := by
  induction hls using IsGraph.induction generalizing e with
  | nil x =>
    simp only [List.nil_append, wordEntry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      mem_bitLists, he, if_true]
  | cons a _ ih =>
    simp only [List.cons_append, wordEntry, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    simp only [ih (mem_bitLists.1 hg), Finset.mul_sum, mul_assoc]

theorem wordEntry_whisker {ls : List P.Layer} {x y : List B} {n : ℤ} (hls : IsGraph ls x y n)
    {l r : List B} {el e er fl f fr : List Bool} (hl : el.length = l.length)
    (hl' : fl.length = l.length) (hr : er.length = r.length)
    (he : e.length = x.length) (hf : f.length = y.length) :
    wordEntry cs (ls.map (Layer.whisker l r)) (el ++ (e ++ er)) (fl ++ (f ++ fr)) =
      if el = fl ∧ er = fr then P.fractionAction cs (subexpression cs l el) (wordEntry cs ls e f)
      else 0 := by
  induction hls using IsGraph.induction generalizing e with
  | nil x =>
    have h₁ : el ++ (e ++ er) = fl ++ (f ++ fr) ↔ el = fl ∧ e = f ∧ er = fr := by
      refine ⟨fun h => ?_, fun h => by rw [h.1, h.2.1, h.2.2]⟩
      obtain ⟨h, h'⟩ := List.append_inj h (hl.trans hl'.symm)
      exact ⟨h, List.append_inj h' (he.trans hf.symm)⟩
    simp only [List.map_nil, wordEntry, h₁, apply_ite (P.fractionAction cs _), map_one, map_zero]
    split_ifs <;> simp_all
  | cons a _ ih =>
    simp only [List.map_cons, wordEntry]
    rw [sum_bitLists_append hl hr (m := a.top.length) (by simp [Layer.top_whisker])]
    · by_cases hh : el = fl ∧ er = fr
      · rw [if_pos hh, map_sum]
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [Layer.entry_whisker a hl hl he (mem_bitLists.1 hg), if_pos ⟨rfl, rfl⟩,
          ih (mem_bitLists.1 hg) hf, if_pos hh, map_mul]
      · rw [if_neg hh]
        refine Finset.sum_eq_zero fun g hg => ?_
        rw [ih (mem_bitLists.1 hg) hf, if_neg hh, mul_zero]
    · intro gl g gr hgl hg _ hne
      rw [Layer.entry_whisker a hl hgl he hg,
        if_neg (by rintro ⟨rfl, rfl⟩; simp at hne), zero_mul]

theorem matrixEntry_mul {c d : P.LayerAlgebra} {x y z : List B} {m n : ℤ}
    (hc : c ∈ P.graphCombinations x y m) (hd : d ∈ P.graphCombinations y z n)
    {e : List Bool} (he : e.length = x.length) (f : List Bool) :
    matrixEntry cs e f (c * d) =
      ∑ g ∈ bitLists y.length, matrixEntry cs e g c * matrixEntry cs g f d := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [add_mul, map_add, ha, hb, Finset.sum_add_distrib]
  | smul t a _ ha => simp only [smul_mul_assoc, map_smul, ha, Finset.smul_sum]
  | mem a ha =>
    obtain ⟨ls, hls, rfl⟩ := ha
    induction hd using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp only [mul_add, map_add, ha, hb, Finset.sum_add_distrib]
    | smul t a _ ha => simp only [mul_smul_comm, map_smul, ha, Finset.smul_sum]
    | mem b hb =>
      obtain ⟨ls', _, rfl⟩ := hb
      simp only [← word_append, matrixEntry_word]
      exact wordEntry_append hls he f

theorem matrixEntry_whisker {c : P.LayerAlgebra} {x y : List B} {n : ℤ}
    (hc : c ∈ P.graphCombinations x y n) {l r : List B} {el e er fl f fr : List Bool}
    (hl : el.length = l.length) (hl' : fl.length = l.length) (hr : er.length = r.length)
    (he : e.length = x.length) (hf : f.length = y.length) :
    matrixEntry cs (el ++ (e ++ er)) (fl ++ (f ++ fr)) (whisker l r c) =
      if el = fl ∧ er = fr then P.fractionAction cs (subexpression cs l el) (matrixEntry cs e f c)
      else 0 := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]; split_ifs <;> simp
  | smul t a _ ha => simp only [map_smul, ha]; split_ifs <;> simp [fractionAction_smul]
  | mem a ha =>
    obtain ⟨ls, hls, rfl⟩ := ha
    simp only [whisker_word, matrixEntry_word]
    exact wordEntry_whisker hls hl hl' hr he hf

end CoxeterMatrix.Realization
